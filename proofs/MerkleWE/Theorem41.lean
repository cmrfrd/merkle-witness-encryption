import MerkleWE.Bounds

/-!
# The parameters of Theorem 4.1 (Lemma 3.16, §§4.1–4.4)

This file fixes the concrete parameters of the scheme as computable natural
numbers, exactly as the implementation computes them.

## Definitions

The inputs are `v` (the number of variables of the gap system, `Θ(n)`), the
padded length `n`, the security parameter `λ` (`lam`), the word length `w`,
and the integers `r ≥ 1`, `B ≥ 3` and `a ≥ 1` of Lemma 3.16 and §4.1.

* Lemma 3.16: `d` is the least power of two at least `v^B` and `q` is the least
  power of two at least `12 r d v²`; `M = (v+1)² q^{r+1}`, `k = (v+1)² q` and
  `K = ⌈¾ q d^r⌉`.
* §4.1: `T = M q^a`, `h = ⌈(log(n+2))²/λ⌉` (with the base-two logarithm
  rounded up, `Nat.clog 2 (n+2)`), `τ = h⌈λ/w⌉`, and `D` is the least power of
  two at least `max{2, ⌈T/(kτ)⌉}`.
* §4.4: `η = (Br − 3)/((B+2)(r+1+a) + 2)` and `ε = num/den`.
* `certificate p num den` is a checkable sufficient condition for
  `T^{2−ε} ≤ KD/16`: `(2 − ε)⌈log T⌉ ≤ ⌊log ⌊KD/16⌋⌋`.
* `chooseR` and `chooseB` are the least `r` and `B` of the §4.4 parameter
  choice ("first choose `r` such that `r/(r+1+a) > 1 − ε` … choose `B ≥ 3`
  such that `η > 1 − ε`").
-/

namespace MerkleWE

/-- The inputs of the parameter computation (§4.1). -/
structure Inputs where
  /-- Number of variables of the gap system, `v = Θ(n)`. -/
  v : ℕ
  /-- Padded input length `n = λ + 1 + |C|`. -/
  n : ℕ
  /-- Security parameter `λ`: oracle answers have `λ` bits. -/
  lam : ℕ
  /-- Word length `w`. -/
  w : ℕ
  /-- Lemma 3.16: `r ≥ 1`. -/
  r : ℕ
  /-- Lemma 3.16: `B ≥ 3`. -/
  B : ℕ
  /-- Lemma 3.16: the running-time exponent `a ≥ 1`. -/
  a : ℕ

namespace Inputs

/-- The ranges required by Lemma 3.16 and §4.1. -/
def Valid (p : Inputs) : Prop :=
  2 ≤ p.v ∧ 1 ≤ p.r ∧ 3 ≤ p.B ∧ 1 ≤ p.a ∧ 1 ≤ p.lam ∧ 1 ≤ p.w

/-- `log₂ d`: `d` is the least power of two at least `v^B` (Lemma 3.16). -/
def dExp (p : Inputs) : ℕ := Nat.clog 2 (p.v ^ p.B)

/-- `d`, the least power of two at least `v^B` (Lemma 3.16). -/
def d (p : Inputs) : ℕ := 2 ^ p.dExp

/-- `log₂ q`: `q` is the least power of two at least `12 r d v²` (Lemma 3.16). -/
def qExp (p : Inputs) : ℕ := Nat.clog 2 (12 * p.r * p.d * p.v ^ 2)

/-- `q`, the least power of two at least `12 r d v²` (Lemma 3.16). -/
def q (p : Inputs) : ℕ := 2 ^ p.qExp

/-- The number of columns `M = (v+1)² q^{r+1}` (Lemma 3.16). -/
def M (p : Inputs) : ℕ := (p.v + 1) ^ 2 * p.q ^ (p.r + 1)

/-- The completeness threshold `k = (v+1)² q` (Lemma 3.16). -/
def k (p : Inputs) : ℕ := (p.v + 1) ^ 2 * p.q

/-- The soundness threshold `K = ⌈¾ q d^r⌉` (Lemma 3.16). -/
def K (p : Inputs) : ℕ := (3 * p.q * p.d ^ p.r + 3) / 4

/-- The work bound `T = M q^a` (§4.1). -/
def T (p : Inputs) : ℕ := p.M * p.q ^ p.a

/-- The number of hashes `h = ⌈(⌈log(n+2)⌉)²/λ⌉` (§4.1). -/
def h (p : Inputs) : ℕ := (Nat.clog 2 (p.n + 2) ^ 2 + p.lam - 1) / p.lam

/-- The cost of testing one key, `τ = h⌈λ/w⌉` (§4.1). -/
def tau (p : Inputs) : ℕ := p.h * ((p.lam + p.w - 1) / p.w)

/-- `log₂ D`: `D` is the least power of two at least `max{2, ⌈T/(kτ)⌉}` (§4.1). -/
def DExp (p : Inputs) : ℕ :=
  Nat.clog 2 (max 2 ((p.T + p.k * p.tau - 1) / (p.k * p.tau)))

/-- The number of keys `D`, the least power of two at least
`max{2, ⌈T/(kτ)⌉}` (§4.1). -/
def D (p : Inputs) : ℕ := 2 ^ p.DExp

/-- A checkable sufficient condition for `T^{2−ε} ≤ KD/16` with `ε = num/den`
(§4.4): `(2 − ε)⌈log T⌉ ≤ ⌊log ⌊KD/16⌋⌋`, with the denominators cleared. -/
def certificate (p : Inputs) (num den : ℕ) : Bool :=
  (2 * den - num) * Nat.clog 2 p.T ≤ den * Nat.log 2 (p.K * p.D / 16)

/-- The query budget `⌊T^{2−ε}⌋` of Theorem 4.1, with `ε = num/den`. -/
noncomputable def queries (p : Inputs) (num den : ℕ) : ℕ :=
  ⌊(p.T : ℝ) ^ (2 - (num : ℝ) / den)⌋₊

end Inputs

/-- The exponent `η = (Br − 3)/((B+2)(r+1+a) + 2)` of §4.4: `KD/16` is
`Ω(T^{1+η})`. -/
noncomputable def eta (r a B : ℕ) : ℝ := ((B : ℝ) * r - 3) / ((B + 2) * (r + 1 + a) + 2)

/-- The least `r` with `r/(r+1+a) > 1 − ε` for `ε = num/den` (§4.4, "first
choose `r`"). -/
def chooseR (num den a : ℕ) : ℕ := (den - num) * (1 + a) / num + 1

/-- The least `B ≥ 3` with `η > 1 − ε` for `ε = num/den` (§4.4, "choose an
integer `B ≥ 3`"), or `none` if `c₁ = num·r − (den − num)(1+a) ≤ 0`, in which
case no `B` works. -/
def chooseB (num den a r : ℕ) : Option ℕ :=
  if (den - num) * (1 + a) < num * r then
    some (max 3 ((3 * den + 2 * (den - num) * (r + 2 + a)) / (num * r - (den - num) * (1 + a)) + 1))
  else none

/-! ### Arithmetic helpers -/

/-- Lemma 3.16 (powers of two): `⌈log₂(2^e x)⌉ = e + ⌈log₂ x⌉` for `x ≥ 1`. -/
theorem clog_two_pow_mul (e x : ℕ) (hx : 0 < x) : Nat.clog 2 (2 ^ e * x) = e + Nat.clog 2 x := by
  apply eq_of_forall_ge_iff
  intro c
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  constructor
  · intro h
    have hec : e ≤ c := by
      by_contra hlt
      have h1 : 2 ^ c < 2 ^ e := Nat.pow_lt_pow_right one_lt_two (by omega)
      have h2 : 2 ^ e ≤ 2 ^ e * x := Nat.le_mul_of_pos_right _ hx
      omega
    have h2 : 2 ^ e * x ≤ 2 ^ e * 2 ^ (c - e) := by rwa [← pow_add, Nat.add_sub_cancel' hec]
    have hx' : x ≤ 2 ^ (c - e) := Nat.le_of_mul_le_mul_left h2 (pow_pos two_pos e)
    have := (Nat.clog_le_iff_le_pow one_lt_two).2 hx'
    omega
  · intro h
    have hc : Nat.clog 2 x ≤ c - e := by omega
    rw [Nat.clog_le_iff_le_pow one_lt_two] at hc
    calc 2 ^ e * x ≤ 2 ^ e * 2 ^ (c - e) := Nat.mul_le_mul_left _ hc
      _ = 2 ^ c := by rw [← pow_add]; congr 1; omega

/-- §4.1 (rounding): `x ≤ n ⌈x/n⌉`. -/
theorem le_mul_ceilDiv (x n : ℕ) (hn : 0 < n) : x ≤ n * ((x + n - 1) / n) := by
  have h := Nat.lt_mul_div_succ (x + n - 1) hn
  rw [mul_add, mul_one] at h
  omega

/-- §4.1 (rounding): `⌈x/n⌉ ≤ y ↔ x ≤ n y`. -/
theorem ceilDiv_le_iff (x n y : ℕ) (hn : 0 < n) : (x + n - 1) / n ≤ y ↔ x ≤ n * y := by
  rw [Nat.div_le_iff_le_mul_add_pred hn]
  omega

/-- §4.1 (rounding): `2^E ≤ τ 2^c ↔ E − ⌊log₂ τ⌋ ≤ c` for `τ ≥ 1`. -/
theorem two_pow_le_mul_iff (E c τ : ℕ) (hτ : 0 < τ) :
    2 ^ E ≤ τ * 2 ^ c ↔ E - Nat.log 2 τ ≤ c := by
  have hL1 : 2 ^ Nat.log 2 τ ≤ τ := Nat.pow_log_le_self 2 hτ.ne'
  have hL2 : τ < 2 ^ (Nat.log 2 τ + 1) := Nat.lt_pow_succ_log_self one_lt_two τ
  constructor
  · intro h
    by_contra hlt
    have h1 : τ * 2 ^ c < 2 ^ (Nat.log 2 τ + 1) * 2 ^ c :=
      Nat.mul_lt_mul_of_pos_right hL2 (pow_pos two_pos c)
    have h2 : 2 ^ (Nat.log 2 τ + 1) * 2 ^ c ≤ 2 ^ E := by
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  · intro h
    calc 2 ^ E ≤ 2 ^ (Nat.log 2 τ + c) := Nat.pow_le_pow_right two_pos (by omega)
      _ = 2 ^ Nat.log 2 τ * 2 ^ c := pow_add _ _ _
      _ ≤ τ * 2 ^ c := Nat.mul_le_mul_right _ hL1

/-- §4.4 (rounding of `ε`): `1 − num/den < x/c ↔ (den − num) c < x den`. -/
theorem one_sub_lt_div_iff {num den x c : ℕ} (hden : 0 < den) (hnd : num ≤ den) (hc : 0 < c) :
    (1 : ℝ) - num / den < x / c ↔ (den - num) * c < x * den := by
  have hdenr : (0 : ℝ) < den := by exact_mod_cast hden
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  rw [show (1 : ℝ) - num / den = ((den - num : ℕ) : ℝ) / den by
    rw [Nat.cast_sub hnd]; field_simp]
  rw [div_lt_div_iff₀ hdenr hcr]
  norm_cast

namespace Inputs

variable (p : Inputs)

/-! ### Positivity -/

/-- Lemma 3.16: `d ≥ 1`. -/
theorem d_pos : 0 < p.d := pow_pos two_pos _

/-- Lemma 3.16: `q ≥ 1`. -/
theorem q_pos : 0 < p.q := pow_pos two_pos _

/-- §4.1: `D ≥ 1`. -/
theorem D_pos : 0 < p.D := pow_pos two_pos _

/-- Lemma 3.16: `k ≥ 1`. -/
theorem k_pos : 0 < p.k := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) p.q_pos

/-- Lemma 3.16: `K ≥ 1`. -/
theorem K_pos : 0 < p.K := by
  unfold K
  have h1 : 0 < p.q * p.d ^ p.r := Nat.mul_pos p.q_pos (pow_pos p.d_pos _)
  have h2 : 3 * p.q * p.d ^ p.r = 3 * (p.q * p.d ^ p.r) := by ring
  apply Nat.div_pos _ (by norm_num)
  omega

/-- §4.1: `h ≥ 1` (for `λ ≥ 1`). -/
theorem h_pos (hp : p.Valid) : 0 < p.h := by
  obtain ⟨-, -, -, -, hlam, -⟩ := hp
  have hc : 0 < Nat.clog 2 (p.n + 2) := Nat.clog_pos one_lt_two (by omega)
  have hc2 : 0 < Nat.clog 2 (p.n + 2) ^ 2 := pow_pos hc 2
  unfold h
  apply Nat.div_pos _ (by omega)
  omega

/-- §4.1: `τ ≥ 1` (for `λ, w ≥ 1`). -/
theorem tau_pos (hp : p.Valid) : 0 < p.tau := by
  have hh := p.h_pos hp
  obtain ⟨-, -, -, -, hlam, hw⟩ := hp
  unfold tau
  exact Nat.mul_pos hh (Nat.div_pos (by omega) (by omega))

/-- Lemma 3.16: `12 r d v² ≥ 48` (for `r ≥ 1`, `v ≥ 2`). -/
theorem qArg_ge (hp : p.Valid) : 48 ≤ 12 * p.r * p.d * p.v ^ 2 := by
  obtain ⟨hv, hr, -⟩ := hp
  have hd : 1 ≤ p.d := p.d_pos
  have hv2 : 4 ≤ p.v ^ 2 := by nlinarith
  calc 48 = 12 * 1 * 1 * 4 := by norm_num
    _ ≤ 12 * p.r * p.d * p.v ^ 2 := by gcongr

/-- Lemma 3.16: `q ≥ 48`. -/
theorem q_ge (hp : p.Valid) : 48 ≤ p.q :=
  (p.qArg_ge hp).trans (Nat.le_pow_clog one_lt_two _)

/-- Lemma 3.16: `d ≤ q`. -/
theorem d_le_q (hp : p.Valid) : p.d ≤ p.q := by
  obtain ⟨hv, hr, -⟩ := hp
  have h1 : p.d ≤ 12 * p.r * p.d * p.v ^ 2 := by
    have : 12 * p.r * p.d * p.v ^ 2 = p.d * (12 * p.r * p.v ^ 2) := by ring
    rw [this]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
      (pow_pos (by omega) _))
  exact h1.trans (Nat.le_pow_clog one_lt_two _)

/-- Lemma 3.16: `K ≥ 36`, so in particular `KD ≥ 16`. -/
theorem K_ge (hp : p.Valid) : 36 ≤ p.K := by
  unfold K
  have hq := p.q_ge hp
  have hdr : 1 ≤ p.d ^ p.r := pow_pos p.d_pos _
  have h1 : 48 ≤ p.q * p.d ^ p.r := hq.trans (Nat.le_mul_of_pos_right _ hdr)
  have h2 : 3 * p.q * p.d ^ p.r = 3 * (p.q * p.d ^ p.r) := by ring
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- §4.4: `⌊KD/16⌋ ≥ 1`. -/
theorem one_le_KD_div (hp : p.Valid) : 1 ≤ p.K * p.D / 16 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hK := p.K_ge hp
  have hD : 1 ≤ p.D := p.D_pos
  nlinarith

/-! ### Closed forms -/

/-- **Lemma 3.16, closed form of `q`.** `log₂ q = log₂ d + ⌈log₂(12 r v²)⌉`. -/
theorem qExp_eq (hp : p.Valid) : p.qExp = p.dExp + Nat.clog 2 (12 * p.r * p.v ^ 2) := by
  obtain ⟨hv, hr, -⟩ := hp
  unfold qExp d
  rw [show 12 * p.r * 2 ^ p.dExp * p.v ^ 2 = 2 ^ p.dExp * (12 * p.r * p.v ^ 2) by ring]
  exact clog_two_pow_mul _ _ (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (pow_pos (by omega) _))

/-- Lemma 3.16: `log₂ q ≥ 6`. -/
theorem qExp_ge (hp : p.Valid) : 6 ≤ p.qExp := by
  unfold qExp
  by_contra h
  have h1 : Nat.clog 2 (12 * p.r * p.d * p.v ^ 2) ≤ 5 := by omega
  rw [Nat.clog_le_iff_le_pow one_lt_two] at h1
  have := p.qArg_ge hp
  norm_num at h1
  omega

/-- **Lemma 3.16, closed form of `K`.** `K = ⌈¾ q d^r⌉ = 3 · 2^{log₂ q + r log₂ d − 2}`. -/
theorem K_eq (hp : p.Valid) : p.K = 3 * 2 ^ (p.qExp + p.r * p.dExp - 2) := by
  have hE : 2 ≤ p.qExp + p.r * p.dExp := by have := p.qExp_ge hp; omega
  have hqd : p.q * p.d ^ p.r = 2 ^ (p.qExp + p.r * p.dExp) := by
    unfold q d
    rw [← pow_mul, ← pow_add, mul_comm p.dExp p.r]
  obtain ⟨E', hE'⟩ : ∃ E', p.qExp + p.r * p.dExp = E' + 2 := ⟨_, (Nat.sub_add_cancel hE).symm⟩
  unfold K
  rw [mul_assoc, hqd, hE', Nat.add_sub_cancel, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

/-- **Lemma 3.16, closed form of `M`.** `M = (v+1)² 2^{(r+1) log₂ q}`. -/
theorem M_eq : p.M = (p.v + 1) ^ 2 * 2 ^ (p.qExp * (p.r + 1)) := by
  unfold M q
  rw [← pow_mul]

/-- **Lemma 3.16, closed form of `k`.** `k = (v+1)² 2^{log₂ q}`. -/
theorem k_eq : p.k = (p.v + 1) ^ 2 * 2 ^ p.qExp := rfl

/-- **§4.1, closed form of `T`.** `T = (v+1)² 2^{(r+1+a) log₂ q}`. -/
theorem T_eq : p.T = (p.v + 1) ^ 2 * 2 ^ (p.qExp * (p.r + 1 + p.a)) := by
  unfold T M q
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← mul_add]

/-- §4.1: `T = k q^{r+a}`. -/
theorem T_eq_k_mul : p.T = p.k * 2 ^ ((p.r + p.a) * p.qExp) := by
  unfold T M k q
  ring

/-- §4.1: `D` is characterized by `log₂ D ≤ c ↔ (c ≥ 1 ∧ T ≤ kτ 2^c)`. -/
theorem DExp_le_iff (hp : p.Valid) (c : ℕ) :
    p.DExp ≤ c ↔ 1 ≤ c ∧ p.T ≤ p.k * p.tau * 2 ^ c := by
  have hkτ : 0 < p.k * p.tau := Nat.mul_pos p.k_pos (p.tau_pos hp)
  unfold DExp
  rw [Nat.clog_le_iff_le_pow one_lt_two, max_le_iff, ceilDiv_le_iff _ _ _ hkτ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra h
    have : c = 0 := by omega
    subst this
    norm_num at h1
  · rintro ⟨h1, h2⟩
    exact ⟨by calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ c := Nat.pow_le_pow_right two_pos h1, h2⟩

/-- **§4.1, closed form of `D`.** `log₂ D = max(1, (r+a) log₂ q − ⌊log₂ τ⌋)`. -/
theorem DExp_eq (hp : p.Valid) :
    p.DExp = max 1 ((p.r + p.a) * p.qExp - Nat.log 2 p.tau) := by
  apply eq_of_forall_ge_iff
  intro c
  rw [p.DExp_le_iff hp, max_le_iff, p.T_eq_k_mul, mul_assoc,
    Nat.mul_le_mul_left_iff p.k_pos, two_pow_le_mul_iff _ _ _ (p.tau_pos hp)]

/-! ### §4.2: rounding `D` -/

/-- **§4.2.** `T ≤ kτD`. -/
theorem T_le_kτD (hp : p.Valid) : p.T ≤ p.k * p.tau * p.D :=
  ((p.DExp_le_iff hp p.DExp).1 le_rfl).2

/-- **§4.2.** If `D > 2` (the rounding is not at the floor `2`), `kτD < 2T`. -/
theorem kτD_lt_two_T (hp : p.Valid) (hD : 2 < p.D) : p.k * p.tau * p.D < 2 * p.T := by
  have hE : 2 ≤ p.DExp := by
    by_contra h
    have : p.D ≤ 2 := by
      unfold D
      calc 2 ^ p.DExp ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
        _ = 2 := by norm_num
    omega
  have hnot := (p.DExp_le_iff hp (p.DExp - 1)).not.1 (by omega)
  have hlt : p.k * p.tau * 2 ^ (p.DExp - 1) < p.T := by
    by_contra h
    exact hnot ⟨by omega, not_lt.1 h⟩
  have hD2 : p.D = 2 * 2 ^ (p.DExp - 1) := by
    unfold D
    rw [← pow_succ']
    congr 1
    omega
  rw [hD2]
  calc p.k * p.tau * (2 * 2 ^ (p.DExp - 1)) = 2 * (p.k * p.tau * 2 ^ (p.DExp - 1)) := by ring
    _ < 2 * p.T := by omega

/-- **Lemma 3.16.** `K ≤ M`. -/
theorem K_le_M (hp : p.Valid) : p.K ≤ p.M := by
  have h1 : p.K ≤ p.q * p.d ^ p.r := by
    unfold K
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
    have : 3 * p.q * p.d ^ p.r = 3 * (p.q * p.d ^ p.r) := by ring
    omega
  have h2 : p.q * p.d ^ p.r ≤ p.q ^ (p.r + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (p.d_le_q hp) _)
  have h3 : p.q ^ (p.r + 1) ≤ p.M := by
    unfold M
    exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  omega

/-! ### §4.4: the query budget -/

/-- **§4.4 (`T^{2−ε} ≤ KD/16`).** If the certificate holds, then
`T^{2−ε} ≤ KD/16` for `ε = num/den ≤ 2`. -/
theorem rpow_le_of_certificate (hp : p.Valid) {num den : ℕ}
    (hcert : p.certificate num den = true) (hden : 0 < den) (hnum : num ≤ 2 * den) :
    (p.T : ℝ) ^ (2 - (num : ℝ) / den) ≤ (p.K : ℝ) * p.D / 16 := by
  have hcert' : (2 * den - num) * Nat.clog 2 p.T ≤ den * Nat.log 2 (p.K * p.D / 16) := by
    simpa [certificate] using hcert
  set cT := Nat.clog 2 p.T
  set L := Nat.log 2 (p.K * p.D / 16)
  have hdenr : (0 : ℝ) < den := by exact_mod_cast hden
  have hx : 0 ≤ 2 - (num : ℝ) / den := by
    rw [sub_nonneg, div_le_iff₀ hdenr]
    exact_mod_cast hnum
  have hT : (p.T : ℝ) ≤ (2 : ℝ) ^ cT := by exact_mod_cast Nat.le_pow_clog one_lt_two p.T
  have hexp : (cT : ℝ) * (2 - (num : ℝ) / den) ≤ L := by
    have h1 : ((2 * den - num : ℕ) : ℝ) = 2 * den - num := by
      rw [Nat.cast_sub hnum]; push_cast; ring
    have h2 : ((2 * den - num : ℕ) : ℝ) * cT ≤ den * L := by exact_mod_cast hcert'
    rw [h1] at h2
    have h3 : (cT : ℝ) * (2 - (num : ℝ) / den) = ((2 * den - num) * cT) / den := by
      field_simp
    rw [h3, div_le_iff₀ hdenr]
    linarith
  have hL : ((2 ^ L : ℕ) : ℝ) ≤ ((p.K * p.D / 16 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by have := p.one_le_KD_div hp; omega)
  have hfloor : ((p.K * p.D / 16 : ℕ) : ℝ) ≤ (p.K : ℝ) * p.D / 16 := by
    have := Nat.cast_div_le (α := ℝ) (m := p.K * p.D) (n := 16)
    push_cast at this
    exact this
  calc (p.T : ℝ) ^ (2 - (num : ℝ) / den) ≤ ((2 : ℝ) ^ cT) ^ (2 - (num : ℝ) / den) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hT hx
    _ = (2 : ℝ) ^ ((cT : ℝ) * (2 - (num : ℝ) / den)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ L : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := hL
    _ ≤ _ := hfloor

/-- **§4.4 (the paper's `T^{2−ε} ≤ KD/16`), as a query bound.** If the
certificate holds, the query budget `Q = ⌊T^{2−ε}⌋` satisfies `16 Q ≤ KD`,
the hypothesis of Lemma 3.11's last step. -/
theorem query_bound_of_certificate (hp : p.Valid) {num den : ℕ}
    (hcert : p.certificate num den = true) (hden : 0 < den) (hnum : num ≤ 2 * den) :
    16 * p.queries num den ≤ p.K * p.D := by
  have h := p.rpow_le_of_certificate hp hcert hden hnum
  have hq : (p.queries num den : ℝ) ≤ (p.T : ℝ) ^ (2 - (num : ℝ) / den) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : ((16 * p.queries num den : ℕ) : ℝ) ≤ ((p.K * p.D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

end Inputs

/-! ### §4.4: choosing `r` and `B` -/

/-- §4.4 (choice of `r`): `(den − num)(r+1+a) < r · den ↔ (den − num)(1+a) < num · r`. -/
theorem r_cond_iff {num den : ℕ} (hnd : num ≤ den) (r a : ℕ) :
    (den - num) * (r + 1 + a) < r * den ↔ (den - num) * (1 + a) < num * r := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hnd
  rw [Nat.add_sub_cancel_left]
  have h1 : e * (r + 1 + a) = e * r + e * (1 + a) := by ring
  have h2 : r * (num + e) = num * r + e * r := by ring
  rw [h1, h2]
  omega

/-- §4.4 (choice of `r`): the condition `r/(r+1+a) > 1 − ε` in natural numbers. -/
theorem r_cond_real_iff {num den : ℕ} (hden : 0 < den) (hnd : num ≤ den) (r a : ℕ) :
    (1 : ℝ) - num / den < r / (r + 1 + a) ↔ (den - num) * (1 + a) < num * r := by
  rw [show ((r : ℝ) + 1 + a) = ((r + 1 + a : ℕ) : ℝ) by push_cast; ring,
    one_sub_lt_div_iff hden hnd (by omega), r_cond_iff hnd]

/-- **§4.4, "first choose `r` such that `r/(r+1+a) > 1 − ε`".** `chooseR`
satisfies the condition. -/
theorem chooseR_spec {num den : ℕ} (hnum : 0 < num) (hnd : num ≤ den) (a : ℕ) :
    (1 : ℝ) - num / den < (chooseR num den a : ℝ) / (chooseR num den a + 1 + a) := by
  rw [r_cond_real_iff (by omega) hnd]
  exact Nat.lt_mul_div_succ _ hnum

/-- **§4.4, choice of `r`.** `chooseR` is the least `r` with
`r/(r+1+a) > 1 − ε`. -/
theorem chooseR_least {num den : ℕ} (hnum : 0 < num) (hnd : num ≤ den) (a r : ℕ)
    (hr : r < chooseR num den a) : ¬((1 : ℝ) - num / den < r / (r + 1 + a)) := by
  rw [r_cond_real_iff (by omega) hnd, not_lt]
  have hr' : r ≤ (den - num) * (1 + a) / num := by unfold chooseR at hr; omega
  calc num * r ≤ num * ((den - num) * (1 + a) / num) := Nat.mul_le_mul_left _ hr'
    _ ≤ (den - num) * (1 + a) := Nat.mul_div_le _ _

/-- §4.4 (choice of `B`): the key identity
`den(Br − 3) − (den − num)((B+2)(r+1+a) + 2) = B c₁ − (3 den + 2(den − num)(r+2+a))`
with `c₁ = num r − (den − num)(1+a)`. -/
theorem eta_identity (num den r a B : ℝ) :
    (B * r - 3) * den - (den - num) * ((B + 2) * (r + 1 + a) + 2) =
      (num * r - (den - num) * (1 + a)) * B - (3 * den + 2 * (den - num) * (r + 2 + a)) := by
  ring

/-- §4.4 (choice of `B`): `η > 1 − ε` as a comparison of polynomials. -/
theorem eta_cond_iff {num den : ℕ} (hden : 0 < den) (r a B : ℕ) :
    (1 : ℝ) - num / den < eta r a B ↔
      (3 * den + 2 * (den - num) * (r + 2 + a) : ℝ) < (num * r - (den - num) * (1 + a)) * B := by
  have hdenr : (0 : ℝ) < den := by exact_mod_cast hden
  have hpos : (0 : ℝ) < ((B : ℝ) + 2) * (r + 1 + a) + 2 := by positivity
  unfold eta
  rw [show (1 : ℝ) - num / den = (den - num) / den by field_simp, div_lt_div_iff₀ hdenr hpos]
  have := eta_identity num den r a B
  constructor <;> intro h <;> linarith

/-- **§4.4, "choose an integer `B ≥ 3` such that `η > 1 − ε`".** If `chooseB`
returns `B`, then `η(r, a, B) > 1 − ε`. -/
theorem chooseB_spec {num den a r B : ℕ} (hden : 0 < den) (hnd : num ≤ den)
    (h : chooseB num den a r = some B) : (1 : ℝ) - num / den < eta r a B := by
  unfold chooseB at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [eta_cond_iff hden]
  set c₁ := num * r - (den - num) * (1 + a)
  set N := 3 * den + 2 * (den - num) * (r + 2 + a)
  have hc₁ : 0 < c₁ := by omega
  have hN : N < c₁ * (N / c₁ + 1) := Nat.lt_mul_div_succ N hc₁
  have hB : N < c₁ * max 3 (N / c₁ + 1) :=
    hN.trans_le (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hc₁r : (c₁ : ℝ) = num * r - (den - num) * (1 + a) := by
    simp only [c₁]
    rw [Nat.cast_sub hc.le]
    push_cast [Nat.cast_sub hnd]
    ring
  have hNr : (N : ℝ) = 3 * den + 2 * (den - num) * (r + 2 + a) := by
    simp only [N]
    push_cast [Nat.cast_sub hnd]
    ring
  have hBr : (N : ℝ) < c₁ * (max 3 (N / c₁ + 1) : ℕ) := by exact_mod_cast hB
  rw [hc₁r, hNr] at hBr
  exact hBr

/-- **§4.4, choice of `B`.** `chooseB` is the least `B ≥ 3` with `η > 1 − ε`. -/
theorem chooseB_least {num den a r B : ℕ} (hden : 0 < den) (hnd : num ≤ den)
    (h : chooseB num den a r = some B) (B' : ℕ) (hB'3 : 3 ≤ B') (hB' : B' < B) :
    ¬((1 : ℝ) - num / den < eta r a B') := by
  unfold chooseB at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [eta_cond_iff hden, not_lt]
  set c₁ := num * r - (den - num) * (1 + a)
  set N := 3 * den + 2 * (den - num) * (r + 2 + a)
  have hB'le : B' ≤ N / c₁ := by
    rcases le_total 3 (N / c₁ + 1) with h3 | h3
    · rw [max_eq_right h3] at hB'; omega
    · rw [max_eq_left h3] at hB'; omega
  have hle : c₁ * B' ≤ N := (Nat.mul_le_mul_left _ hB'le).trans (Nat.mul_div_le _ _)
  have hc₁r : (c₁ : ℝ) = num * r - (den - num) * (1 + a) := by
    simp only [c₁]
    rw [Nat.cast_sub hc.le]
    push_cast [Nat.cast_sub hnd]
    ring
  have hNr : (N : ℝ) = 3 * den + 2 * (den - num) * (r + 2 + a) := by
    simp only [N]
    push_cast [Nat.cast_sub hnd]
    ring
  have hler : (c₁ : ℝ) * B' ≤ N := by exact_mod_cast hle
  rw [hc₁r, hNr] at hler
  exact hler

/-- **§4.4, choice of `B`.** If `chooseB` returns `none`
(`num r ≤ (den − num)(1+a)`), no `B` gives `η > 1 − ε`. -/
theorem chooseB_none {num den a r : ℕ} (hden : 0 < den) (hnd : num ≤ den)
    (h : chooseB num den a r = none) (B : ℕ) : ¬((1 : ℝ) - num / den < eta r a B) := by
  unfold chooseB at h
  split_ifs at h with hc
  rw [eta_cond_iff hden, not_lt]
  have hc' : ((num * r : ℕ) : ℝ) ≤ ((den - num) * (1 + a) : ℕ) := by exact_mod_cast not_lt.1 hc
  push_cast [Nat.cast_sub hnd] at hc'
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hden' : (0 : ℝ) ≤ den := Nat.cast_nonneg den
  have hdn : (0 : ℝ) ≤ den - num := by
    have : (num : ℝ) ≤ den := by exact_mod_cast hnd
    linarith
  have h1 : ((num : ℝ) * r - (den - num) * (1 + a)) * B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hB
  have h2 : (0 : ℝ) ≤ 3 * den + 2 * (den - num) * (r + 2 + a) := by positivity
  linarith

/-- §4.4: for `r = chooseR`, `chooseB` returns a value. -/
theorem chooseB_chooseR_isSome {num den : ℕ} (hnum : 0 < num) (a : ℕ) :
    ∃ B, chooseB num den a (chooseR num den a) = some B := by
  unfold chooseB
  rw [if_pos (by unfold chooseR; exact Nat.lt_mul_div_succ _ hnum)]
  exact ⟨_, rfl⟩

/-- **§4.4, the parameter choice.** For `ε = num/den ∈ (0, 1]` and every `a`,
`r = chooseR` and `B = chooseB r` satisfy `B ≥ 3`, `r/(r+1+a) > 1 − ε` and
`η(r, a, B) > 1 − ε`. -/
theorem choose_spec {num den : ℕ} (hnum : 0 < num) (hnd : num ≤ den) (a : ℕ) :
    ∃ B, chooseB num den a (chooseR num den a) = some B ∧ 3 ≤ B ∧
      (1 : ℝ) - num / den < (chooseR num den a : ℝ) / (chooseR num den a + 1 + a) ∧
      (1 : ℝ) - num / den < eta (chooseR num den a) a B := by
  obtain ⟨B, hB⟩ := chooseB_chooseR_isSome (den := den) hnum a
  refine ⟨B, hB, ?_, chooseR_spec hnum hnd a, chooseB_spec (by omega) hnd hB⟩
  unfold chooseB at hB
  split_ifs at hB
  obtain rfl := Option.some.inj hB
  exact le_max_left _ _

/-- **§4.4, "first choose `r` such that `r/(r+1+a) > 1 − ε`".** Such an
`r ≥ 1` exists (witness `chooseR`). -/
theorem exists_r {num den : ℕ} (hnum : 0 < num) (hnd : num ≤ den) (a : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ (1 : ℝ) - num / den < r / (r + 1 + a) :=
  ⟨chooseR num den a, Nat.le_add_left 1 _, chooseR_spec hnum hnd a⟩

/-- **§4.4, "we can choose an integer `B ≥ 3` such that `η > 1 − ε`".** For
every `r` with `r/(r+1+a) > 1 − ε`, such a `B` exists (witness `chooseB`). -/
theorem exists_B {num den r a : ℕ} (hden : 0 < den) (hnd : num ≤ den)
    (hr : (1 : ℝ) - num / den < r / (r + 1 + a)) :
    ∃ B, 3 ≤ B ∧ (1 : ℝ) - num / den < eta r a B := by
  rw [r_cond_real_iff hden hnd] at hr
  have hsome : chooseB num den a r =
      some (max 3 ((3 * den + 2 * (den - num) * (r + 2 + a)) /
        (num * r - (den - num) * (1 + a)) + 1)) := by
    unfold chooseB
    rw [if_pos hr]
  exact ⟨_, le_max_left _ _, chooseB_spec hden hnd hsome⟩

/-! ### The minimum degree for `ε = 1/2` -/

/-- **Introduction / §4.4: for `ε = ½` and `a = 1`, `T` has degree at least
`72`.** `T = Θ(v^{(B+2)(r+1+a)+2})`, and `η > ½` forces
`(B+2)(r+1+1) + 2 ≥ 72`. -/
theorem min_degree_half {r B : ℕ} (hr : 1 ≤ r) (hB : 3 ≤ B) (h : (1 : ℝ) / 2 < eta r 1 B) :
    72 ≤ (B + 2) * (r + 1 + 1) + 2 := by
  have hpos : (0 : ℝ) < ((B : ℝ) + 2) * (r + 1 + 1) + 2 := by positivity
  unfold eta at h
  push_cast at h
  rw [div_lt_div_iff₀ (by norm_num) hpos] at h
  have h' : (B + 2) * (r + 1 + 1) + 2 + 6 < 2 * (B * r) := by
    have : ((B : ℝ) + 2) * (r + 1 + 1) + 2 + 6 < 2 * (B * r) := by linarith
    exact_mod_cast this
  by_contra hlt
  have hB' : B < 22 := by nlinarith
  have hr' : r < 12 := by nlinarith
  have key : ∀ B < 22, ∀ r < 12, 3 ≤ B → 1 ≤ r → (B + 2) * (r + 1 + 1) + 2 + 6 < 2 * (B * r) →
      72 ≤ (B + 2) * (r + 1 + 1) + 2 := by decide
  exact hlt (key B hB' r hr' hB hr h')

/-- The bound `72` of `min_degree_half` is attained: `r = 5`, `B = 8` give
`η = 37/72 > ½` and degree `(8+2)(5+1+1) + 2 = 72`. -/
theorem min_degree_half_tight : (1 : ℝ) / 2 < eta 5 1 8 ∧ (8 + 2) * (5 + 1 + 1) + 2 = 72 := by
  refine ⟨?_, by norm_num⟩
  unfold eta
  norm_num

end MerkleWE
