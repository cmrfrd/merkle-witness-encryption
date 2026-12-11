import MerkleWE.Circuit

/-!
# Lemma 3.16, front end I: the Tseitin 3-CNF and Song's preprocessing

The reduction of Lemma 3.16 (WE paper, App. A.1) starts by converting the circuit `C` to a 3-CNF
"by introducing gate variables [Tse68], so that a witness extends to the gate values by evaluating
`C`". Song's §3.3 then cleans the formula before the sparse quadratic encoding of his Lemma 3.2
(`MerkleWE.Lemma316.FrontEnd.Encoding`): "Delete tautological clauses, repeated literals, and
unused variables. If deleting repeated literals leaves a clause with fewer than three literals,
repeat one of the survivors until it has exactly three."

The encoding choices are frozen with the Rust implementation (`src/gap/`, `conventions.md`):

* A literal `⟨w, pos⟩` (`Lit`) is true iff wire `w` has the value `pos`.
* **Tseitin** (`tseitin`). For gate `i` with inputs `a = inA i`, `b = inB i`, output wire
  `o = n + i` and table `t`, and for `(α, β)` in the order `(0,0), (0,1), (1,0), (1,1)`, the clause
  `[⟨a, ¬α⟩, ⟨b, ¬β⟩, ⟨o, t(α, β)⟩]`, which says "if `a = α` and `b = β` then `o = t(α, β)`".
  After all gates, the output clause `[⟨out, true⟩]`.
* **Preprocessing** (`preprocess`), clause by clause, keeping the clause order and duplicate
  clauses: drop a clause with a complementary pair (`Clause.isTaut`); drop repeated literals,
  keeping first occurrences in order (core `List.eraseDups`, not Mathlib's `List.dedup`); pad to
  three literals with copies of literal 0 (`pad3`: `[l] ↦ [l,l,l]`, `[l₁,l₂] ↦ [l₁,l₂,l₁]`).
  Unused variables disappear by themselves, since the encoding gives bits only to occurrences.

Song handles an empty clause and an empty formula by fixed promise instances, and App. A.1 replaces
a trivially true or false formula by a fixed one. Neither case arises here: Tseitin clauses are
nonempty, every gate clause keeps its literal on `o` (distinct from `a` and `b`), and the output
clause is never a tautology, so `gapCNF C ≠ []` (`gapCNF_ne_nil`).

## Results

* `tseitin_wireVal`: under the wire values of `C` on `x`, every gate clause holds, so the formula
  evaluates to `C(x)`.
* `wireVal_of_tseitin`, `eval_of_tseitin`: a satisfying assignment `σ` is the wire assignment of
  its own input bits, so `C(σ↾inputs) = 1`.
* `tseitin_sat_iff`: the Tseitin formula is satisfiable iff `C` is (App. A.1).
* `preprocess_eval`, `gapCNF_eval_iff`: preprocessing preserves the value of the formula under
  every assignment (Song §3.3).
* `gapCNF_shape`, `gapCNF_no_compl`, `pad3_mem`: the clause-shape facts. Every clause has exactly
  three literals (`Clause3 = Fin 3 → Lit`), and is `pad3 l` for a nonempty, duplicate-free list `l`
  of at most three literals of one Tseitin clause; no clause contains a complementary pair.
* `gapCNF_ne_nil`, `length_gapCNF_le`: `1 ≤ #clauses ≤ 4g + 1`.
-/

namespace MerkleWE.Lemma316

open MerkleWE

/-! ### Literals, clauses and formulas -/

/-- A literal of the Tseitin formula (App. A.1, Song §3.3): wire `var` with polarity `pos`. It is
true iff the value of wire `var` is `pos`. -/
structure Lit where
  /-- The wire (the formula's variable). -/
  var : ℕ
  /-- `true` for the positive literal `w`, `false` for the negated literal `¬w`. -/
  pos : Bool
  deriving DecidableEq, Repr

namespace Lit

/-- The truth value of a literal under the wire assignment `σ`. -/
def eval (σ : ℕ → Bool) (l : Lit) : Bool := if l.pos then σ l.var else !σ l.var

/-- The complementary literal. -/
def neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

/-- The complementary literal has the opposite value. -/
theorem eval_neg (σ : ℕ → Bool) (l : Lit) : l.neg.eval σ = !l.eval σ := by
  cases l with | mk w p => cases p <;> simp [eval, neg]

/-- A literal is true iff its wire has the value `pos`. -/
theorem eval_eq_true_iff (σ : ℕ → Bool) (l : Lit) : l.eval σ = true ↔ σ l.var = l.pos := by
  cases l with | mk w p => cases p <;> simp [eval]

end Lit

/-- A clause: the disjunction of its literals. -/
abbrev Clause := List Lit

/-- A CNF formula: the conjunction of its clauses. -/
abbrev CNF := List Clause

/-- The value of a clause under `σ`. -/
def Clause.eval (σ : ℕ → Bool) (cl : Clause) : Bool := cl.any (Lit.eval σ)

/-- The value of a CNF formula under `σ`. -/
def CNF.eval (σ : ℕ → Bool) (φ : CNF) : Bool := φ.all (Clause.eval σ)

/-- A clause with exactly three literals (Song §3.3, after preprocessing). -/
abbrev Clause3 := Fin 3 → Lit

/-- The value of a three-literal clause under `σ`. -/
def Clause3.eval (σ : ℕ → Bool) (cl : Clause3) : Bool :=
  (cl 0).eval σ || (cl 1).eval σ || (cl 2).eval σ

/-- A 3-CNF formula (Song §3.3): a list of three-literal clauses. -/
abbrev CNF3 := List Clause3

/-- The value of a 3-CNF formula under `σ`. -/
def CNF3.eval (σ : ℕ → Bool) (φ : CNF3) : Bool := φ.all (Clause3.eval σ)

/-- A clause holds iff one of its literals is true. -/
theorem Clause.eval_eq_true_iff (σ : ℕ → Bool) (cl : Clause) :
    Clause.eval σ cl = true ↔ ∃ l ∈ cl, l.eval σ = true := by
  simp [Clause.eval, List.any_eq_true]

/-- A CNF formula holds iff every clause holds. -/
theorem CNF.eval_eq_true_iff (σ : ℕ → Bool) (φ : CNF) :
    CNF.eval σ φ = true ↔ ∀ cl ∈ φ, Clause.eval σ cl = true := by
  simp [CNF.eval, List.all_eq_true]

/-- A three-literal clause holds iff one of its positions holds a true literal. -/
theorem Clause3.eval_eq_true_iff (σ : ℕ → Bool) (cl : Clause3) :
    Clause3.eval σ cl = true ↔ ∃ t, (cl t).eval σ = true := by
  simp only [Clause3.eval, Bool.or_eq_true, Fin.exists_fin_succ, Fin.exists_fin_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact h.elim

/-- A 3-CNF formula holds iff every clause holds. -/
theorem CNF3.eval_eq_true_iff (σ : ℕ → Bool) (φ : CNF3) :
    CNF3.eval σ φ = true ↔ ∀ cl ∈ φ, Clause3.eval σ cl = true := by
  simp [CNF3.eval, List.all_eq_true]

/-! ### The Tseitin formula (App. A.1) -/

variable (C : Circuit)

/-- App. A.1 (Tseitin's gate variables). The four clauses of gate `i`: for `(α, β)` in the order
`(0,0), (0,1), (1,0), (1,1)`, the clause `[⟨inA i, ¬α⟩, ⟨inB i, ¬β⟩, ⟨n + i, op i α β⟩]`. -/
def gateClauses (i : Fin C.g) : CNF :=
  [(false, false), (false, true), (true, false), (true, true)].map fun ab =>
    [⟨C.inA i, !ab.1⟩, ⟨C.inB i, !ab.2⟩, ⟨C.n + i, C.op i ab.1 ab.2⟩]

/-- App. A.1. The output clause `[⟨out, true⟩]`. -/
def outClause : Clause := [⟨C.out, true⟩]

/-- App. A.1. The Tseitin formula of `C`: the gate clauses in gate order, then the output
clause. -/
def tseitin : CNF := (List.finRange C.g).flatMap (gateClauses C) ++ [outClause C]

/-- The four clauses of gate `i` hold iff wire `n + i` carries the gate's value. -/
theorem gateClauses_eval (σ : ℕ → Bool) (i : Fin C.g) :
    CNF.eval σ (gateClauses C i) = true ↔
      σ (C.n + i) = C.op i (σ (C.inA i)) (σ (C.inB i)) := by
  simp only [gateClauses, CNF.eval, Clause.eval, List.map_cons, List.map_nil, List.all_cons,
    List.all_nil, List.any_cons, List.any_nil, Lit.eval, Bool.not_false, Bool.not_true,
    Bool.and_true, Bool.or_false]
  cases ha : σ (C.inA i) <;> cases hb : σ (C.inB i) <;> cases ho : σ (C.n + i) <;>
    cases C.op i false false <;> cases C.op i false true <;> cases C.op i true false <;>
    cases C.op i true true <;> simp

/-- App. A.1. The Tseitin formula holds iff every gate output carries its gate's value and the
output wire is `1`. -/
theorem tseitin_eval (σ : ℕ → Bool) :
    CNF.eval σ (tseitin C) = true ↔
      (∀ i : Fin C.g, σ (C.n + i) = C.op i (σ (C.inA i)) (σ (C.inB i))) ∧ σ C.out = true := by
  rw [tseitin, CNF.eval, List.all_append, List.all_flatMap, Bool.and_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hg, ho⟩
    refine ⟨fun i => (gateClauses_eval C σ i).1 (hg i), ?_⟩
    simpa [outClause, Clause.eval, Lit.eval] using ho
  · rintro ⟨hg, ho⟩
    exact ⟨fun i => (gateClauses_eval C σ i).2 (hg i), by simpa [outClause, Clause.eval, Lit.eval]⟩

/-- App. A.1 ("a witness extends to the gate values by evaluating `C`"). Under the wire values of
`C` on `x`, the Tseitin formula evaluates to `C(x)`. -/
theorem tseitin_wireVal (x : Fin C.n → Bool) : CNF.eval (C.wireVal x) (tseitin C) = C.eval x := by
  rw [Bool.eq_iff_iff, tseitin_eval]
  exact ⟨fun h => h.2, fun h => ⟨fun i => C.wireVal_gate x i, h⟩⟩

/-- App. A.1. A satisfying assignment of the Tseitin formula is the wire assignment of its own
input bits. -/
theorem wireVal_of_tseitin {σ : ℕ → Bool} (h : CNF.eval σ (tseitin C) = true) :
    ∀ w, w < C.n + C.g → C.wireVal (fun j => σ j) w = σ w := by
  have hg := ((tseitin_eval C σ).1 h).1
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hn : w < C.n
    · simpa using C.wireVal_input (fun j => σ j) ⟨w, hn⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin C.g, w = C.n + i := ⟨⟨w - C.n, by omega⟩, by simp; omega⟩
      have hA := C.hA i
      have hB := C.hB i
      rw [C.wireVal_gate, ih _ hA (by omega), ih _ hB (by omega), hg i]

/-- App. A.1. A satisfying assignment of the Tseitin formula restricts to a satisfying input of
`C`. -/
theorem eval_of_tseitin {σ : ℕ → Bool} (h : CNF.eval σ (tseitin C) = true) :
    C.eval (fun j => σ j) = true := by
  rw [Circuit.eval, wireVal_of_tseitin C h _ C.out.isLt]
  exact ((tseitin_eval C σ).1 h).2

/-- App. A.1. The Tseitin formula of `C` is satisfiable iff `C` is. -/
theorem tseitin_sat_iff : (∃ σ, CNF.eval σ (tseitin C) = true) ↔ C.Satisfiable := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨_, eval_of_tseitin C h⟩
  · rintro ⟨x, hx⟩
    exact ⟨C.wireVal x, by rw [tseitin_wireVal, hx]⟩

/-- Tseitin clauses have between one and three literals. -/
theorem tseitin_shape : ∀ cl ∈ tseitin C, cl ≠ [] ∧ cl.length ≤ 3 := by
  intro cl hcl
  simp only [tseitin, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_singleton] at hcl
  rcases hcl with ⟨i, hi⟩ | rfl
  · simp only [gateClauses, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp
  · simp [outClause]

/-- The Tseitin formula has `4g + 1` clauses. -/
theorem length_tseitin : (tseitin C).length = 4 * C.g + 1 := by
  simp [tseitin, gateClauses, List.length_flatMap, List.sum_replicate, mul_comm]

/-! ### Song's preprocessing (§3.3) -/

/-- Song §3.3. A clause is a tautology when it contains a complementary pair. -/
def Clause.isTaut (cl : Clause) : Bool := cl.any fun l => cl.contains l.neg

/-- Song §3.3 (padding). Pad a list of at most three literals to exactly three by appending copies
of literal 0: position `t` holds `l[t]` if it exists and `l[0]` otherwise. -/
def pad3 (l : List Lit) : Clause3 := fun t => l.getD t (l.getD 0 ⟨0, true⟩)

/-- Song §3.3, one clause: drop a tautology; otherwise drop repeated literals keeping first
occurrences (`List.eraseDups`) and pad to three literals. -/
def prepClause (cl : Clause) : Option Clause3 :=
  if Clause.isTaut cl then none else some (pad3 cl.eraseDups)

/-- Song §3.3. Preprocess a formula clause by clause, keeping the clause order and duplicate
clauses. -/
def preprocess (φ : CNF) : CNF3 := φ.filterMap prepClause

/-- WE paper App. A.1 + Song §3.3. The preprocessed Tseitin 3-CNF of `C`, the input of Song's
sparse quadratic encoding (Lemma 3.2). -/
def gapCNF : CNF3 := preprocess (tseitin C)

/-- Song §3.3. A clause is a tautology iff it contains a literal and its complement. -/
theorem isTaut_eq_true_iff (cl : Clause) :
    Clause.isTaut cl = true ↔ ∃ l ∈ cl, l.neg ∈ cl := by
  simp [Clause.isTaut, List.any_eq_true]

/-- A tautology holds under every assignment. -/
theorem Clause.eval_of_isTaut {cl : Clause} (h : Clause.isTaut cl = true) (σ : ℕ → Bool) :
    Clause.eval σ cl = true := by
  obtain ⟨l, hl, hn⟩ := (isTaut_eq_true_iff cl).1 h
  rw [Clause.eval_eq_true_iff]
  cases he : l.eval σ
  · exact ⟨l.neg, hn, by rw [Lit.eval_neg, he]; rfl⟩
  · exact ⟨l, hl, he⟩

/-- Dropping repeated literals does not lengthen a clause. -/
theorem length_eraseDups_le (l : List Lit) : l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.length_cons]
      have hf := List.length_filter_le (fun b => !b == a) as
      simp only [List.length_cons] at h
      have := ih (List.filter (fun b => !b == a) as).length (by omega) _ rfl
      omega

/-- Song §3.3. After `List.eraseDups` no literal is repeated. -/
theorem nodup_eraseDups (l : List Lit) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      have hf := List.length_filter_le (fun b => !b == a) as
      simp only [List.length_cons] at h
      refine ⟨?_, ih (List.filter (fun b => !b == a) as).length (by omega) _ rfl⟩
      rw [List.mem_eraseDups, List.mem_filter]
      simp

/-- Dropping repeated literals keeps a nonempty clause nonempty. -/
theorem eraseDups_ne_nil {l : List Lit} (h : l ≠ []) : l.eraseDups ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rw [List.eraseDups_cons]; exact List.cons_ne_nil _ _

/-- Song §3.3. Dropping repeated literals does not change the value of a clause. -/
theorem Clause.eval_eraseDups (σ : ℕ → Bool) (cl : Clause) :
    Clause.eval σ cl.eraseDups = Clause.eval σ cl := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [List.mem_eraseDups]

/-- Song §3.3. Every padded position holds a literal of the list. -/
theorem pad3_mem {l : List Lit} (hl : l ≠ []) (t : Fin 3) : pad3 l t ∈ l := by
  have h0 : 0 < l.length := List.length_pos_iff.2 hl
  unfold pad3
  by_cases ht : (t : ℕ) < l.length
  · rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_getElem _ _ h0]
    exact List.getElem_mem _

/-- Song §3.3. Padding keeps every literal of a list of at most three literals. -/
theorem mem_pad3 {l : List Lit} (hl : l.length ≤ 3) {a : Lit} (ha : a ∈ l) :
    ∃ t, pad3 l t = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  exact ⟨⟨i, by omega⟩, by simp only [pad3]; rw [List.getD_eq_getElem _ _ hi]⟩

/-- Song §3.3. Padding a nonempty list of at most three literals does not change its value. -/
theorem pad3_eval (σ : ℕ → Bool) {l : List Lit} (hl : l ≠ []) (hl3 : l.length ≤ 3) :
    Clause3.eval σ (pad3 l) = Clause.eval σ l := by
  rw [Bool.eq_iff_iff, Clause3.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, pad3_mem hl t, ht⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨t, rfl⟩ := mem_pad3 hl3 ha
    exact ⟨t, he⟩

/-- Song §3.3. A dropped clause is a tautology, so it holds under every assignment. -/
theorem prepClause_eq_none {cl : Clause} (h : prepClause cl = none) (σ : ℕ → Bool) :
    Clause.eval σ cl = true := by
  unfold prepClause at h
  split_ifs at h with ht
  exact Clause.eval_of_isTaut ht σ

/-- Song §3.3. A kept clause has the value of the original clause. -/
theorem prepClause_eq_some {cl : Clause} (hne : cl ≠ []) (h3 : cl.length ≤ 3) {c : Clause3}
    (h : prepClause cl = some c) (σ : ℕ → Bool) : Clause3.eval σ c = Clause.eval σ cl := by
  unfold prepClause at h
  split_ifs at h with ht
  cases h
  rw [pad3_eval σ (eraseDups_ne_nil hne) ((length_eraseDups_le cl).trans h3),
    Clause.eval_eraseDups]

/-- Song §3.3. Preprocessing a formula whose clauses have one to three literals preserves its
value under every assignment. -/
theorem preprocess_eval (σ : ℕ → Bool) {φ : CNF} (hφ : ∀ cl ∈ φ, cl ≠ [] ∧ cl.length ≤ 3) :
    CNF3.eval σ (preprocess φ) = CNF.eval σ φ := by
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    have hcl := hφ cl (by simp)
    have ih' := ih fun c hc => hφ c (by simp [hc])
    unfold preprocess at ih' ⊢
    rw [List.filterMap_cons]
    cases hp : prepClause cl with
    | none =>
      simp only [CNF.eval, List.all_cons, prepClause_eq_none hp σ, Bool.true_and]
      exact ih'
    | some c =>
      simp only [CNF3.eval, CNF.eval, List.all_cons, prepClause_eq_some hcl.1 hcl.2 hp σ]
      rw [← CNF3.eval, ih', CNF.eval]

/-- Song §3.3 applied to App. A.1: preprocessing preserves the value of the Tseitin formula under
every assignment. -/
theorem gapCNF_eval_iff (σ : ℕ → Bool) : CNF3.eval σ (gapCNF C) = CNF.eval σ (tseitin C) :=
  preprocess_eval σ (tseitin_shape C)

/-- The preprocessed formula is satisfiable iff `C` is. -/
theorem gapCNF_sat_iff : (∃ σ, CNF3.eval σ (gapCNF C) = true) ↔ C.Satisfiable := by
  simp only [gapCNF_eval_iff]
  exact tseitin_sat_iff C

/-- The clauses of `gapCNF C` are the padded, deduplicated non-tautological Tseitin clauses. -/
theorem mem_gapCNF {c : Clause3} :
    c ∈ gapCNF C ↔ ∃ cl ∈ tseitin C, Clause.isTaut cl = false ∧ c = pad3 cl.eraseDups := by
  simp only [gapCNF, preprocess, List.mem_filterMap, prepClause]
  constructor
  · rintro ⟨cl, hcl, h⟩
    split_ifs at h with ht
    cases h
    exact ⟨cl, hcl, by simpa using ht, rfl⟩
  · rintro ⟨cl, hcl, ht, rfl⟩
    exact ⟨cl, hcl, by simp [ht]⟩

/-- Song §3.3 (clause shape). Every clause of `gapCNF C` has exactly three literals: it is
`pad3 l` for a nonempty, duplicate-free list `l` of at most three literals, all taken from one
Tseitin clause. -/
theorem gapCNF_shape {c : Clause3} (hc : c ∈ gapCNF C) :
    ∃ cl ∈ tseitin C, ∃ l : List Lit, l ≠ [] ∧ l.length ≤ 3 ∧ l.Nodup ∧ (∀ a ∈ l, a ∈ cl) ∧
      c = pad3 l := by
  obtain ⟨cl, hcl, -, rfl⟩ := (mem_gapCNF C).1 hc
  have hs := tseitin_shape C cl hcl
  exact ⟨cl, hcl, cl.eraseDups, eraseDups_ne_nil hs.1, (length_eraseDups_le cl).trans hs.2,
    nodup_eraseDups cl, fun a ha => List.mem_eraseDups.1 ha, rfl⟩

/-- Song §3.3 (clause shape). No clause of `gapCNF C` contains a complementary pair: two
positions on the same wire hold the same literal. -/
theorem gapCNF_no_compl {c : Clause3} (hc : c ∈ gapCNF C) (s t : Fin 3)
    (h : (c s).var = (c t).var) : c s = c t := by
  obtain ⟨cl, hcl, ht, rfl⟩ := (mem_gapCNF C).1 hc
  have hne := eraseDups_ne_nil (tseitin_shape C cl hcl).1
  have hs := List.mem_eraseDups.1 (pad3_mem hne s)
  have ht' := List.mem_eraseDups.1 (pad3_mem hne t)
  cases hps : (pad3 cl.eraseDups s).pos <;> cases hpt : (pad3 cl.eraseDups t).pos
  · cases e1 : pad3 cl.eraseDups s; cases e2 : pad3 cl.eraseDups t
    simp_all
  · exfalso
    have : (pad3 cl.eraseDups s).neg = pad3 cl.eraseDups t := by
      cases e1 : pad3 cl.eraseDups s; cases e2 : pad3 cl.eraseDups t
      simp_all [Lit.neg]
    have h1 := (isTaut_eq_true_iff cl).2 ⟨_, hs, by rw [this]; exact ht'⟩
    rw [ht] at h1
    exact Bool.false_ne_true h1
  · exfalso
    have : (pad3 cl.eraseDups t).neg = pad3 cl.eraseDups s := by
      cases e1 : pad3 cl.eraseDups s; cases e2 : pad3 cl.eraseDups t
      simp_all [Lit.neg]
    have h1 := (isTaut_eq_true_iff cl).2 ⟨_, ht', by rw [this]; exact hs⟩
    rw [ht] at h1
    exact Bool.false_ne_true h1
  · cases e1 : pad3 cl.eraseDups s; cases e2 : pad3 cl.eraseDups t
    simp_all

/-- App. A.1 / Song §3.3. The output clause survives preprocessing, so the formula is never
empty (no promise instance is needed). -/
theorem gapCNF_ne_nil : gapCNF C ≠ [] := by
  have : prepClause (outClause C) = some (pad3 [⟨C.out, true⟩]) := by
    simp [prepClause, outClause, Clause.isTaut, Lit.neg, List.eraseDups_cons]
  simp [gapCNF, preprocess, tseitin, List.filterMap_append, this]

/-- At most `4g + 1` clauses survive preprocessing. -/
theorem length_gapCNF_le : (gapCNF C).length ≤ 4 * C.g + 1 :=
  (List.length_filterMap_le _ _).trans (length_tseitin C).le

/-- At least one clause survives preprocessing. -/
theorem one_le_length_gapCNF : 1 ≤ (gapCNF C).length :=
  List.length_pos_iff.2 (gapCNF_ne_nil C)

end MerkleWE.Lemma316
