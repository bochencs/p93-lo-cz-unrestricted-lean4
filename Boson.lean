module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset Equiv ComplexConjugate
noncomputable section
namespace Photon

variable {Mode : Type} {num : ℕ}

def wave (cols : Fin num → Mode → ℂ) (rows : Fin num → Mode) : ℂ :=
  (Matrix.of fun input output => cols input (rows output)).permanent

def rest {α : Type} (vec : Fin (num+1) → α) (idx : Fin (num+1)) (slot : Fin num) :=
  vec (swap 0 idx slot.succ)

theorem laplace (cols : Fin (num+1) → Mode → ℂ) (rows : Fin (num+1) → Mode) :
    wave cols rows = ∑ idx, cols idx (rows 0) * wave (rest cols idx) (rows ∘ Fin.succ) := by
  unfold wave Matrix.permanent
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Fin.prod_univ_succ, Matrix.of_apply,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, rest, Function.comp_apply]

theorem reorder (cols : Fin num → Mode → ℂ) (rows : Fin num → Mode) (perm : Perm (Fin num)) :
    wave cols (rows ∘ perm) = wave cols rows :=
  Matrix.permanent_permute_rows perm (Matrix.of fun input output => cols input (rows output))

variable [Fintype Mode]

def Iso {Idx : Type} [DecidableEq Idx] (cols : Idx → Mode → ℂ) : Prop :=
  ∀ first second, ∑ row, cols first row * conj (cols second row) = if first = second then 1 else 0

theorem iso_rest {cols : Fin (num+1) → Mode → ℂ} (orth : Iso cols) (idx : Fin (num+1)) :
    Iso (rest cols idx) := by
  intro first second
  unfold Iso at orth
  simp [rest, orth]

theorem mass {cols : Fin num → Mode → ℂ} (orth : Iso cols) :
    ∑ rows, ‖wave cols rows‖ ^ 2 = (num.factorial : ℝ) := by
  classical
  unfold Iso at orth
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    wave, Matrix.permanent, Matrix.of_apply, map_sum, map_prod, sum_mul, mul_sum]
  rw [sum_comm]
  have diag (left right : Perm (Fin num)) :
      (∑ rows : Fin num → Mode, (∏ slot, cols (left slot) (rows slot)) *
        ∏ slot, conj (cols (right slot) (rows slot))) = if left = right then 1 else (0 : ℂ) := by
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun slot row => cols (left slot) row * conj (cols (right slot) row))]
    simp only [orth]
    split_ifs with same
    · simp [same]
    · obtain ⟨slot, diff⟩ := not_forall.mp (mt Equiv.ext same)
      exact prod_eq_zero (mem_univ slot) (ite_eq_right diff)
  have aux : ∀ right : Perm (Fin num),
      (∑ rows : Fin num → Mode, ∑ left : Perm (Fin num), (∏ slot, cols (left slot) (rows slot)) *
        ∏ slot, conj (cols (right slot) (rows slot))) = 1 := by
    intro right; rw [sum_comm]; simp [diag]
  simp_rw [aux]
  simp [Fintype.card_perm]

theorem bessel {Idx : Type} [Fintype Idx] {cols : Fin num → Mode → ℂ} (orth : Iso cols)
    (states : Idx → Fin num → Mode)
    (unique : Function.Injective (fun pair : Idx × Perm (Fin num) => states pair.1 ∘ pair.2)) :
    ∑ idx, ‖wave cols (states idx)‖ ^ 2 ≤ 1 := by
  classical
  have bound := sum_le_sum_of_injOn (s := univ) (t := univ)
    (f := fun pair : Idx × Perm (Fin num) => ‖wave cols (states pair.1)‖ ^ 2)
    (g := fun rows => ‖wave cols rows‖ ^ 2)
    (fun pair => states pair.1 ∘ pair.2) unique.injOn (subset_univ _)
    (by intro pair _; rw [reorder]) (by intros; exact sq_nonneg _)
  rw [mass orth, Fintype.sum_prod_type] at bound
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum] at bound
  exact le_of_mul_le_mul_left (bound.trans_eq (mul_one _).symm)
    (by exact_mod_cast Nat.factorial_pos num : (0 : ℝ) < num.factorial)

#print axioms laplace
#print axioms reorder
#print axioms iso_rest
#print axioms mass
#print axioms bessel
