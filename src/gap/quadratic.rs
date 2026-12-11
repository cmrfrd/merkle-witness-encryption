//! Homogeneous quadratic forms over `𝔽₂` and the systems Song's
//! construction encodes (Song §3.3).

use alloc::vec::Vec;

use crate::Error;

/// The most monomials a form may have. Song's encoding forms have at most
/// five (Lemma 3.2), and the soundness proof (Lemma 6.2) uses exactly this:
/// a form couples at most five entries of the table, whose `5ρ < W_iso`
/// atoms Vandermonde isolation can separate.
pub const MAX_MONOMIALS: usize = 5;

/// A homogeneous quadratic form `h(z) = Σ_{(i,j)} z_i z_j` over `𝔽₂`, stored
/// as its set of monomials `(i, j)` with `i ≤ j` (Song §3.3).
///
/// Each monomial sits at one ordered position. The form is never
/// symmetrized: in characteristic two the copies at `(i, j)` and `(j, i)`
/// would cancel. Song's linear conditions of Definition 3.10(c) read the
/// form the same way, as `Σ_{(i,j)} u_{i,j,k} = 0`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Form {
    monomials: Vec<(usize, usize)>,
}

impl Form {
    /// The form `Σ_{(i, j) ∈ terms} z_i z_j`. Pairs are normalized to
    /// `i ≤ j`, and repeated monomials cancel in pairs.
    ///
    /// ```
    /// use merkle_witness_encryption::gap::Form;
    ///
    /// // z0 z1 + z1 z0 + z2² = z2².
    /// let form = Form::new(&[(0, 1), (1, 0), (2, 2)]);
    /// assert_eq!(form.monomials(), &[(2, 2)]);
    /// assert!(form.eval(&[true, true, true]));
    /// ```
    #[must_use]
    pub fn new(terms: &[(usize, usize)]) -> Self {
        let mut sorted: Vec<(usize, usize)> =
            terms.iter().map(|&(i, j)| (i.min(j), i.max(j))).collect();
        sorted.sort_unstable();
        let mut monomials: Vec<(usize, usize)> = Vec::with_capacity(sorted.len());
        for monomial in sorted {
            if monomials.last() == Some(&monomial) {
                monomials.pop();
            } else {
                monomials.push(monomial);
            }
        }
        Self { monomials }
    }

    /// The monomials `(i, j)`, `i ≤ j`, in increasing order.
    #[must_use]
    pub fn monomials(&self) -> &[(usize, usize)] {
        &self.monomials
    }

    /// `h(z) ∈ 𝔽₂`; `true` means the form does not vanish at `z`.
    ///
    /// # Panics
    ///
    /// Panics if a monomial index is out of range for `z`.
    #[must_use]
    pub fn eval(&self, z: &[bool]) -> bool {
        self.monomials
            .iter()
            .filter(|&&(i, j)| z[i] && z[j])
            .count()
            % 2
            == 1
    }

    /// The largest index of a monomial, or `None` for the zero form.
    fn max_index(&self) -> Option<usize> {
        self.monomials.iter().map(|&(_, j)| j).max()
    }
}

/// A system of homogeneous quadratic forms `h^{(1)}, …, h^{(L)}` in
/// `z = (z_0, z_1, …, z_n)`, each with at most [`MAX_MONOMIALS`] monomials.
///
/// It is *satisfiable* if some `x ∈ 𝔽₂^n` makes `z = (1, x)` a root of every
/// form. Song's Lemma 3.2 turns a 3-CNF into such a system, and
/// [`super::front_end::Encoding::system`] does so for circuits.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QuadraticSystem {
    vars: usize,
    forms: Vec<Form>,
}

impl QuadraticSystem {
    /// The system of `forms` in `n = vars` variables `z_1, …, z_n` and the
    /// homogenizing `z_0`.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidStatement`] if a monomial index exceeds `n`,
    /// or a form has more than [`MAX_MONOMIALS`] monomials (Song's sparsity
    /// hypothesis).
    pub fn new(vars: usize, forms: Vec<Form>) -> Result<Self, Error> {
        let valid = forms.iter().all(|form| {
            form.monomials.len() <= MAX_MONOMIALS && form.max_index().is_none_or(|j| j <= vars)
        });
        if valid {
            Ok(Self { vars, forms })
        } else {
            Err(Error::InvalidStatement)
        }
    }

    /// `n`, the number of variables besides `z_0`.
    #[must_use]
    pub fn vars(&self) -> usize {
        self.vars
    }

    /// The forms, in order.
    #[must_use]
    pub fn forms(&self) -> &[Form] {
        &self.forms
    }

    /// Returns `true` if `z = (1, x)` is a root of every form, and `false`
    /// if not or if `x` does not have `n` entries.
    #[must_use]
    pub fn is_root(&self, x: &[bool]) -> bool {
        if x.len() != self.vars {
            return false;
        }
        let z: Vec<bool> = core::iter::once(true).chain(x.iter().copied()).collect();
        self.forms.iter().all(|form| !form.eval(&z))
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    #[test]
    fn forms_normalize_and_cancel() {
        let form = Form::new(&[(2, 1), (0, 0), (1, 2), (3, 0), (1, 2)]);
        assert_eq!(form.monomials(), &[(0, 0), (0, 3), (1, 2)]);
        assert_eq!(Form::new(&[(1, 0), (0, 1)]), Form::default());
        assert!(!Form::default().eval(&[true]));
        // x1 = 1, homogenized: z0² + z0 z1.
        let one = Form::new(&[(0, 0), (0, 1)]);
        assert!(!one.eval(&[true, true]));
        assert!(one.eval(&[true, false]));
    }

    #[test]
    fn systems_check_indices_and_sparsity() {
        let six = Form::new(&[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)]);
        assert_eq!(
            QuadraticSystem::new(3, vec![six]),
            Err(Error::InvalidStatement)
        );
        assert_eq!(
            QuadraticSystem::new(2, vec![Form::new(&[(0, 3)])]),
            Err(Error::InvalidStatement)
        );
        let system = QuadraticSystem::new(2, vec![Form::new(&[(1, 2)])]).unwrap();
        assert_eq!(system.vars(), 2);
        assert!(system.is_root(&[true, false]));
        assert!(!system.is_root(&[true, true]));
        assert!(!system.is_root(&[true]), "wrong length");
    }
}
