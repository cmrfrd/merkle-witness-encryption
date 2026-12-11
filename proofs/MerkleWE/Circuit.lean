import Mathlib

/-!
# Boolean circuits (Definition 3.2)

The circuit-satisfiability relation `R_CSAT` of Definition 3.2 consists of the
pairs `(C, w)` with `C(w) = 1`. This file fixes the circuit format used by the
implementation's reduction to syndrome decoding (`MerkleWE.Gadget`).

* A circuit has `n` inputs and `g` gates. Wires are numbered `0, …, n + g - 1`:
  wires `0, …, n - 1` are the inputs and wire `n + i` is the output of gate `i`.
* Every gate is binary with an arbitrary truth table `op i : Bool → Bool → Bool`.
  Its two inputs are wires `inA i, inB i < n + i`, so the circuit is
  topologically ordered. The two inputs may coincide (a NOT gate is
  `op i = fun a _ => !a` with `inA i = inB i`).
* `out` is the output wire.
* `wireVal x w` is the value of wire `w` on input `x`, defined by well-founded
  recursion on `w`; `eval x = wireVal x out`.

The implementation also requires `n ≥ 1`. None of the results below need that
hypothesis, so the structure does not carry it.
-/

namespace MerkleWE

/-- A Boolean circuit with `n` inputs and `g` binary gates in topological order
(Definition 3.2). Gate `i` computes `op i` on wires `inA i` and `inB i`, both
below its own output wire `n + i`. -/
structure Circuit where
  /-- Number of input wires. -/
  n : ℕ
  /-- Number of gates. -/
  g : ℕ
  /-- Truth table of gate `i`. -/
  op : Fin g → Bool → Bool → Bool
  /-- First input wire of gate `i`. -/
  inA : Fin g → ℕ
  /-- Second input wire of gate `i` (may equal `inA i`). -/
  inB : Fin g → ℕ
  /-- Gates read only earlier wires. -/
  hA : ∀ i, inA i < n + i
  /-- Gates read only earlier wires. -/
  hB : ∀ i, inB i < n + i
  /-- The output wire. -/
  out : Fin (n + g)

namespace Circuit

/-- The value of wire `w` on input `x`. Input wires read `x`; wire `n + i`
applies gate `i` to the values of its (earlier) input wires. Wires outside
`0, …, n + g - 1` are `false`. -/
def wireVal (C : Circuit) (x : Fin C.n → Bool) (w : ℕ) : Bool :=
  if h : w < C.n then x ⟨w, h⟩
  else if h' : w - C.n < C.g then
    C.op ⟨w - C.n, h'⟩ (wireVal C x (C.inA ⟨w - C.n, h'⟩)) (wireVal C x (C.inB ⟨w - C.n, h'⟩))
  else false
termination_by w
decreasing_by
  · have := C.hA ⟨w - C.n, h'⟩; simp only at this; omega
  · have := C.hB ⟨w - C.n, h'⟩; simp only at this; omega

variable (C : Circuit)

/-- The output of the circuit on input `x`: `C(x)` in Definition 3.2. -/
def eval (x : Fin C.n → Bool) : Bool := C.wireVal x C.out

/-- `C` is satisfiable: some input makes it output `1`. -/
def Satisfiable : Prop := ∃ x, C.eval x = true

/-- Input wire `j`, as a wire index. -/
def inputWire (j : Fin C.n) : Fin (C.n + C.g) := Fin.castAdd C.g j

/-- The first input wire of gate `i`, as a wire index. -/
def wireA (i : Fin C.g) : Fin (C.n + C.g) := ⟨C.inA i, by have := C.hA i; omega⟩

/-- The second input wire of gate `i`, as a wire index. -/
def wireB (i : Fin C.g) : Fin (C.n + C.g) := ⟨C.inB i, by have := C.hB i; omega⟩

/-- The output wire `n + i` of gate `i`, as a wire index. -/
def wireOut (i : Fin C.g) : Fin (C.n + C.g) := ⟨C.n + i, by omega⟩

/-- Definition 3.2 (wire numbering): input `j` is wire `j`. -/
@[simp] theorem inputWire_val (j : Fin C.n) : (C.inputWire j : ℕ) = j := rfl
/-- Definition 3.2 (wire numbering): the first input of gate `i` is wire `inA i`. -/
@[simp] theorem wireA_val (i : Fin C.g) : (C.wireA i : ℕ) = C.inA i := rfl
/-- Definition 3.2 (wire numbering): the second input of gate `i` is wire `inB i`. -/
@[simp] theorem wireB_val (i : Fin C.g) : (C.wireB i : ℕ) = C.inB i := rfl
/-- Definition 3.2 (wire numbering): the output of gate `i` is wire `n + i`. -/
@[simp] theorem wireOut_val (i : Fin C.g) : (C.wireOut i : ℕ) = C.n + i := rfl

/-- Definition 3.2: an input wire carries its input bit. -/
theorem wireVal_input (x : Fin C.n → Bool) (j : Fin C.n) : C.wireVal x j = x j := by
  rw [wireVal, dif_pos j.isLt]

/-- Definition 3.2: the output wire `n + i` of gate `i` carries `op i` applied to
the values of the gate's input wires. -/
theorem wireVal_gate (x : Fin C.n → Bool) (i : Fin C.g) :
    C.wireVal x (C.n + i) = C.op i (C.wireVal x (C.inA i)) (C.wireVal x (C.inB i)) := by
  rw [wireVal, dif_neg (by omega), dif_pos (by omega)]
  have hi : (⟨C.n + i - C.n, by omega⟩ : Fin C.g) = i := Fin.ext (by simp)
  rw [hi]

/-- Definition 3.2 (wire numbering): every wire is either an input wire or the
output wire of a gate. -/
theorem wire_cases (w : Fin (C.n + C.g)) :
    (∃ j, w = C.inputWire j) ∨ ∃ i, w = C.wireOut i := by
  by_cases h : (w : ℕ) < C.n
  · exact Or.inl ⟨⟨w, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨w - C.n, by omega⟩, Fin.ext (by simp; omega)⟩

end Circuit

end MerkleWE
