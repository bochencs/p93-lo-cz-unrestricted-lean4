module

public import Boson
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset Equiv
noncomputable section
namespace Photon

abbrev Branch := Fin 2 × Fin 5

def target (bit : Fin 2) : Fin 5 → Fin 7 :=
  ![if bit = 0 then 0 else 1, if bit = 0 then 2 else 3, 4, 5, 6]

def minor (branch : Branch) := rest (target branch.1) branch.2

set_option maxHeartbeats 4000000 in
theorem distinct : ∀ first second : Branch,
    (∀ slot, ∃ other, minor first slot = minor second other) → first = second := by
  decide +kernel

theorem simple : ∀ branch : Branch, ∀ first second,
    minor branch first = minor branch second → first = second := by
  decide +kernel

variable {Mode : Type} [Fintype Mode]

omit [Fintype Mode] in
theorem uniqueMinors (ports : Fin 7 ↪ Mode) : Function.Injective
    (fun pair : Branch × Perm (Fin 4) => (ports ∘ minor pair.1) ∘ pair.2) := by
  rintro ⟨first, left⟩ ⟨second, right⟩ same
  have equal (slot : Fin 4) : minor first (left slot) = minor second (right slot) :=
    ports.injective (congrFun same slot)
  have branch := distinct first second fun slot =>
    ⟨right (left.symm slot), by simpa using equal (left.symm slot)⟩
  subst second
  exact Prod.ext rfl (Equiv.ext fun slot => simple first _ _ (equal slot))

def factor (slot : Fin 5) : ℝ := if slot.val < 2 then 1 else √2 / 2

theorem columnBudget (ports : Fin 7 ↪ Mode) (col : Mode → ℂ)
    (unit : ∑ row, ‖col row‖ ^ 2 = 1) :
    ∑ branch : Branch, (factor branch.2 * ‖col (ports (target branch.1 branch.2))‖)^2 ≤ 1 := by
  classical
  have bound : ∑ idx, ‖col (ports idx)‖ ^ 2 ≤ 1 := by
    rw [← unit]
    exact sum_le_sum_of_injOn ports ports.injective.injOn (subset_univ _)
      (by intros; exact le_rfl) (by intros; exact sq_nonneg _)
  rw [Fintype.sum_prod_type]
  apply le_trans _ bound
  norm_num [Fin.sum_univ_succ, factor, target, mul_pow, div_pow]
  linarith

theorem bellBound (ports : Fin 7 ↪ Mode) {cols : Fin 5 → Mode → ℂ} (orth : Iso cols)
    (amp : ℂ) (bell : ∀ bit, wave cols (ports ∘ target bit) = amp) :
    (4 + 3 * √2) * ‖amp‖ ≤ 5 := by
  let major (branch : Branch) (idx : Fin 5) :=
    factor branch.2 * ‖cols idx (ports (target branch.1 branch.2))‖
  let subwave (branch : Branch) (idx : Fin 5) :=
    ‖wave (rest cols idx) (ports ∘ minor branch)‖
  have perBranch (branch : Branch) : factor branch.2 * ‖amp‖ ≤
      ∑ idx, major branch idx * subwave branch idx := by
    rw [← bell branch.1, ← reorder _ _ (swap 0 branch.2), laplace]
    have pos : 0 ≤ factor branch.2 := by unfold factor; split <;> positivity
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pos).trans
    rw [mul_sum]
    apply sum_le_sum
    intro idx _
    simp only [Function.comp_apply, swap_apply_left, norm_mul, ← mul_assoc]
    exact le_rfl
  have perCol (idx : Fin 5) : ∑ branch, major branch idx * subwave branch idx ≤ 1 := by
    have unit : ∑ row, ‖cols idx row‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      simp [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, orth idx idx]
    have left : ∑ branch, major branch idx ^ 2 ≤ 1 := columnBudget ports _ unit
    have right : ∑ branch, subwave branch idx ^ 2 ≤ 1 :=
      bessel (iso_rest orth idx) (fun branch => ports ∘ minor branch) (uniqueMinors ports)
    have both : ∑ branch, major branch idx * subwave branch idx ≤
        ∑ branch, (major branch idx ^ 2 + subwave branch idx ^ 2) / 2 := by
      exact sum_le_sum fun branch _ => by nlinarith [sq_nonneg (major branch idx - subwave branch idx)]
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib] at both
    linarith
  have total := sum_le_sum (s := univ) fun branch _ => perBranch branch
  rw [sum_comm] at total
  have result := total.trans (sum_le_sum fun idx _ => perCol idx)
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, factor] at result
  linarith

def output (first second : Fin 4) : Fin 5 → Fin 7 :=
  ![first.castLE (by decide), second.castLE (by decide), 4, 5, 6]

def sign (bit slot : Fin 2) : ℂ := if bit = 1 ∧ slot = 1 then -1 else 1

def desired (left right : Fin 2) (first second : Fin 4) : ℂ :=
  if first.val = left.val ∧ second.val ≥ 2 then
    sign left right * sign right (if second = 2 then 0 else 1)
  else 0

variable [DecidableEq Mode]

structure Device (Mode : Type) [Fintype Mode] [DecidableEq Mode] where
  matrix : Mode → Mode → ℂ
  unitary : Iso matrix
  inputs : Fin 7 ↪ Mode
  outputs : Fin 7 ↪ Mode

def Device.occupied (device : Device Mode) (left right : Fin 2) :=
  device.matrix ∘ device.inputs ∘ output (if left = 0 then 0 else 1) (if right = 0 then 2 else 3)

def Device.transition (device : Device Mode) (first second : Fin 4) (left right : Fin 2) :=
  wave (device.occupied left right) (device.outputs ∘ output first second)

def ExactCZ (device : Device Mode) (gate : ℂ) : Prop :=
  ∀ first second : Fin 4, first ≤ second → ∀ left right : Fin 2,
    (∑ row : Fin 2, ∑ col : Fin 2, sign left row * sign right col *
      device.transition first second row col) / 2 =
      desired left right first second * (gate / (↑(√2 : ℝ) : ℂ))

theorem bellOutput (device : Device Mode) {gate : ℂ} (exactGate : ExactCZ device gate) :
    ∀ bit, wave (device.occupied 0 0) (device.outputs ∘ target bit) = gate / ↑(√2 : ℝ) := by
  have combine (first second : Fin 4) (order : first ≤ second) :
      device.transition first second 0 0 =
        (desired 0 0 first second + desired 0 1 first second + desired 1 0 first second +
          desired 1 1 first second) * (gate / ↑(√2 : ℝ)) / 2 := by
    have eqs := exactGate first second order
    norm_num [Fin.sum_univ_succ, sign] at eqs
    linear_combination (eqs.1.1 + eqs.1.2 + eqs.2.1 + eqs.2.2) / 2
  intro bit
  fin_cases bit
  · change device.transition 0 2 0 0 = _
    rw [combine 0 2 (by decide)]
    norm_num [desired, sign]
  · change device.transition 1 3 0 0 = _
    rw [combine 1 3 (by decide)]
    norm_num [desired, sign]

theorem successBound (device : Device Mode) {gate : ℂ} (exactGate : ExactCZ device gate) :
    ‖gate‖ ^ 2 ≤ 25 / (3 + 2 * √2) ^ 2 := by
  have orth : Iso (device.occupied 0 0) := by
    have inj : Function.Injective (output 0 2) := by
      unfold Function.Injective
      decide +kernel
    intro first second
    have orthogonal := device.unitary (device.inputs (output 0 2 first))
      (device.inputs (output 0 2 second))
    simp only [device.inputs.injective.eq_iff, inj.eq_iff] at orthogonal
    exact orthogonal
  have bound := bellBound device.outputs orth _ (bellOutput device exactGate)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_div_assoc, div_le_iff₀ (by positivity)] at bound
  have root : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have scaled : ‖gate‖ * (3 + 2 * √2) ≤ 5 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < √2)
    linarith only [bound, congrArg (fun value => value * ‖gate‖) root]
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) scaled 2).trans_eq (by norm_num)

#print axioms distinct
#print axioms simple
#print axioms uniqueMinors
#print axioms columnBudget
#print axioms bellBound
#print axioms bellOutput
#print axioms successBound
