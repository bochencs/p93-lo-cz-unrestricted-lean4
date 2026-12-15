module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

theorem projected_bound (transmission probability : ℝ)
    (lower : 1 / 4 < transmission) (upper : transmission < 1)
    (nonneg : 0 ≤ probability)
    (weighted : 4 * probability * transmission * (4 * transmission - 1) ≤
      (1 - probability) * (1 - transmission)^3) :
    16 * transmission^2 * probability ≤ 1 := by
  have cube : (1 - transmission)^3 ≤ (3 / 4 : ℝ)^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have endpoint : (4 * transmission + 1) * (1 - transmission)^3 ≤ 4 * transmission := by
    nlinarith [mul_le_mul_of_nonneg_left cube (show 0 ≤ 4 * transmission + 1 by linarith)]
  have step := mul_le_mul_of_nonneg_left endpoint
    (show 0 ≤ (4 * transmission - 1) * probability from
      mul_nonneg (by linarith) nonneg)
  apply le_of_mul_le_mul_right _ (show 0 < (1 - transmission)^3 from
    pow_pos (by linarith) 3)
  linarith only [step, weighted]

theorem normal_bound (transmission probability success : ℝ)
    (lower : 1 / 4 < transmission) (upper : transmission < 1)
    (nonneg : 0 ≤ probability) (scale : success ≤ transmission^2 * probability)
    (weighted : 4 * probability * transmission * (4 * transmission - 1) ≤
      (1 - probability) * (1 - transmission)^3) : success ≤ 1 / 16 := by
  linarith [projected_bound transmission probability lower upper nonneg weighted]

theorem small_amplitude (amplitude : ℝ) (pos : 0 ≤ amplitude)
    (small : amplitude ≤ 1/4) : amplitude^2 ≤ 1/16 := by
  nlinarith

theorem constants : (1/4 : ℝ) * (1-1/4)^2 / (2*(1/2)) = 9/64 ∧
    (9/64 : ℝ) < 1/4 ∧ (1/16 : ℝ) < (0.272)^2 ∧
    (2/27 : ℝ) - (0.272)^2 = 38/421875 ∧ (272/1000 : ℝ)^2 < 2/27 ∧
    (8/17 : ℝ)^2 + (15/17)^2 = 1 ∧ (15/17 : ℝ) ≤ 2*(8/17) ∧
    (1 : ℝ)/(2*(8/17)*(15/17)) = 289/240 ∧ (1 : ℝ)/(15/17) = 17/15 ∧
    (17/15 : ℝ)/2 = 17/30 := by norm_num

theorem phase_bound (large small : ℝ) (pos : 0 ≤ small) (order : small ≤ large) :
    |8/17*large - 15/17*small| ≤ 8/17*large := by
  rw [abs_le]; constructor <;> linarith

noncomputable section

def weight (value : ℝ) := (1-value)^2/value
def gain (value : ℝ) := (1/value-4)*(1-value)
def peak (value : ℝ) := value*(1-2*value)^2

theorem weight_decreases (low high : ℝ) (pos : 0 < low) (order : low ≤ high)
    (upper : high ≤ 1) : weight high ≤ weight low := by
  unfold weight
  exact (div_le_div_of_nonneg_left (sq_nonneg (1-high)) pos order).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) pos.le)

theorem gain_bound (low high : ℝ) (pos : 0 < low) (order : low ≤ high)
    (upper : high ≤ 1) : gain high ≤ max 0 (gain low) ∧
    (1/4 ≤ high → gain high ≤ 0) ∧ 1 + gain low = (1-2*low)^2/low := by
  have highPos : 0 < high := by linarith
  have neg : 1/4 ≤ high → gain high ≤ 0 := by
    intro bound
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_iff₀ highPos).mpr
      (by linarith))) (by linarith)
  refine ⟨?_, neg, ?_⟩
  · by_cases bound : 1/4 ≤ high
    · exact (neg bound).trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    unfold gain
    have inv := one_div_le_one_div_of_le pos order
    have base : 4 ≤ 1/high := (le_div_iff₀ highPos).mpr (by linarith)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · unfold gain; field_simp; ring

theorem peak_bound (middle : ℝ) (pos : 0 < middle) (upper : middle < 1/4) :
    0 < peak middle ∧ peak middle ≤ 2/27 := by
  unfold peak
  constructor
  · exact mul_pos pos (pow_pos (by linarith) 2)
  · nlinarith only [mul_nonneg (show 0 ≤ 2-3*middle by linarith) (sq_nonneg (6*middle-1))]

theorem amplified_strict (low middle high success : ℝ) (order : low ≤ middle)
    (pos : 0 < middle) (upper : middle < 1/4) (nonneg : 0 ≤ high) (loss : high < 1)
    (bound : success ≤ low*high*(1-2*middle)^2) : success < peak middle ∧ success < 2/27 := by
  obtain ⟨positive, limit⟩ := peak_bound middle pos upper
  have strict : success < peak middle := by
    calc
      success ≤ middle*high*(1-2*middle)^2 := bound.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right order nonneg) (sq_nonneg _))
      _ = high * peak middle := by unfold peak; ring
      _ < peak middle := mul_lt_of_lt_one_left positive loss
  exact ⟨strict, strict.trans_le limit⟩

theorem amplified_uniform (middle high entry amplitude : ℝ)
    (pos : 0 < middle) (upper : middle < 1/4) (ordered : middle ≤ high) (loss : high ≤ 1)
    (base : amplitude^2 ≤ high * peak middle)
    (refined : 0.9 < high → amplitude^2 ≤ middle^2 * (1+gain middle*(1-entry^2)))
    (compression : amplitude ≤ max (17/15*entry*(1-middle)^2) (289/240*(1-high)^2)) :
    amplitude < 0.272 := by
  by_contra! bad
  have big : (0.272 : ℝ)^2 ≤ amplitude^2 := pow_le_pow_left₀ (by norm_num) bad 2
  obtain ⟨positive, limit⟩ := peak_bound middle pos upper
  have near : 0.9 < high := by
    linarith [mul_le_mul_of_nonneg_left limit (show 0 ≤ high by linarith)]
  have gap : 0.01 < peak middle - middle^2 := by
    nlinarith [mul_le_of_le_one_left positive.le loss]
  have identity : middle^2 * (1+gain middle*(1-entry^2)) =
      peak middle - (peak middle-middle^2)*entry^2 := by
    unfold gain peak; field_simp; ring
  have tiny : entry < 0.1 := by
    have tight := (refined near).trans_eq identity
    nlinarith only [tight, big, limit, mul_le_mul_of_nonneg_right gap.le (sq_nonneg entry),
      sq_nonneg (entry-0.1)]
  rcases le_max_iff.mp compression with first | second
  · have short : (1-middle)^2 ≤ 1 := by nlinarith
    nlinarith only [first, bad, short, mul_le_mul_of_nonneg_right tiny.le (sq_nonneg (1-middle))]
  · nlinarith

theorem high_split (high root amplitude : ℝ) (pos : 0 ≤ high) (loss : high ≤ 1)
    (square : root^2 = high) (trivialBound : amplitude^2 ≤ high^3)
    (second : amplitude ≤ 289/240*root*(1-high)^2) : amplitude < 0.272 := by
  by_cases cutoff : high ≤ 0.415
  · nlinarith only [trivialBound, pow_le_pow_left₀ pos cutoff 3, sq_nonneg (amplitude-0.272)]
  have small : 1-high ≤ 0.585 := by linarith
  have bound : root*(1-high)^2 ≤ 0.65*0.585^2 := by
    by_cases rootSmall : root ≤ 0.65
    · exact mul_le_mul rootSmall (pow_le_pow_left₀ (by linarith) small 2)
        (sq_nonneg _) (by norm_num)
    have cubic : root*(1-high) ≤ 0.65*(1-0.65^2) := by
      rw [← square]
      have diff : 0 ≤ (root-0.65)*(root^2+0.65*root+0.65^2-1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith only [diff]
    rw [sq, ← mul_assoc, sq, ← mul_assoc]
    exact mul_le_mul (by linarith) small (by linarith) (by norm_num)
  linarith only [bound, second]

theorem middle_cut (middle amplitude : ℝ) (loss : middle ≤ 1)
    (big : 0.272 ≤ amplitude) (first : amplitude ≤ 17/30*(1-middle)^2) : middle < 0.31 := by
  by_contra! contrary
  nlinarith

theorem absorption (low middle high root : ℝ) (pos : 0 < low) (order : low ≤ middle)
    (cut : middle ≤ 0.31) (lower : 0.272 ≤ high) (loss : high < 1)
    (rootPos : 0 ≤ root) (square : root^2 = high) :
    root*(weight low+weight middle+weight high) ≤ weight low+weight middle := by
  have rootLower : 1/2 < root := by nlinarith
  have rootUpper : root < 1 := by nlinarith
  have identity : root*weight high = (1-root)*((1-high)*(1+1/root)) := by
    have rootStrict : 0 < root := by linarith
    unfold weight; rw [← square]; field_simp; ring
  have inv : 1/root < 2 := (div_lt_iff₀ (by linarith : 0 < root)).mpr (by linarith)
  have short : (1-high)*(1+1/root) < 3 := by
    nlinarith only [lower, loss, inv, mul_pos (sub_pos.mpr loss) (sub_pos.mpr inv)]
  have first := weight_decreases low middle pos order (by linarith)
  have second := weight_decreases middle 0.31 (by linarith) cut (by norm_num)
  have endpoint : 3 < 2*weight 0.31 := by norm_num [weight]
  have total : (1-high)*(1+1/root) ≤ weight low + weight middle := by linarith
  linarith only [identity, mul_le_mul_of_nonneg_left total (sub_nonneg.mpr rootUpper.le)]

def rectangle (base ratio : ℝ) := (ratio+1/ratio)*(1+base^2)/4-base

theorem rectangle_identity (base ratio : ℝ) (pos : 0 < base) (ratioPos : 0 < ratio) :
    base/4*(weight (base/ratio)+weight (base*ratio)) = rectangle base ratio := by
  unfold rectangle weight; field_simp; ring

theorem rectangle_monotone (lowBase highBase lowRatio highRatio : ℝ)
    (lower : 0.272 ≤ lowBase) (bases : lowBase ≤ highBase) (upper : highBase ≤ 0.31)
    (start : 1 ≤ lowRatio) (ratios : lowRatio ≤ highRatio) (stop : highRatio ≤ 0.31/0.272) :
    rectangle highBase lowRatio ≤ rectangle lowBase highRatio := by
  have lowPos : 0 < lowRatio := by linarith
  have highPos : 0 < highRatio := by linarith
  have compare : lowRatio+1/lowRatio ≤ highRatio+1/highRatio := by
    have diff : 0 ≤ (highRatio-lowRatio)*(lowRatio*highRatio-1) :=
      mul_nonneg (by linarith) (by nlinarith)
    field_simp
    linarith only [diff]
  have small : highRatio+1/highRatio ≤ 3 := by
    have inv : 1/highRatio ≤ 1 := (div_le_iff₀ highPos).mpr (by linarith)
    linarith
  have step : (highRatio+1/highRatio)*(highBase+lowBase) ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ highBase+lowBase by linarith)]
  unfold rectangle
  linarith only [mul_le_mul_of_nonneg_right compare (show 0 ≤ 1+highBase^2 by positivity),
    mul_le_mul_of_nonneg_right step (sub_nonneg.mpr bases)]

theorem rectangle_endpoint : rectangle 0.272 (0.31/0.272) = 355184901/1317500000 ∧
    (355184901/1317500000 : ℝ) < 272/1000 := by norm_num [rectangle]

theorem nonamplified (low middle high root base ratio amplitude : ℝ)
    (pos : 0 < low) (order : low ≤ middle) (ordered : middle ≤ high) (loss : high < 1)
    (rootPos : 0 ≤ root) (square : root^2 = high)
    (basePos : 0 < base) (ratioLower : 1 ≤ ratio)
    (lowEq : low = base/ratio) (middleEq : middle = base*ratio)
    (scale : amplitude ≤ base) (trivialBound : amplitude^2 ≤ high^3)
    (compression : amplitude ≤ max (17/30*(1-middle)^2) (289/240*root*(1-high)^2))
    (traceBound : amplitude ≤ base/4*(root*(weight low+weight middle+weight high))) :
    amplitude < 0.272 := by
  by_contra! big
  rcases le_max_iff.mp compression with first | second
  · have cut := middle_cut middle amplitude (by linarith) big first
    have baseLower : 0.272 ≤ base := big.trans scale
    have baseUpper : base ≤ middle := by nlinarith
    have ratioUpper : ratio ≤ 0.31/0.272 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 0.272)).mpr
      nlinarith
    have absorb := absorption low middle high root pos order cut.le (by linarith) loss rootPos square
    have combined := traceBound.trans (mul_le_mul_of_nonneg_left absorb (by positivity))
    rw [lowEq, middleEq, rectangle_identity base ratio basePos (by linarith)] at combined
    have bound := combined.trans (rectangle_monotone 0.272 base ratio (0.31/0.272)
      le_rfl baseLower (by linarith) ratioLower ratioUpper le_rfl)
    linarith only [big, bound, rectangle_endpoint.1, rectangle_endpoint.2]
  · exact (high_split high root amplitude (by linarith) loss.le square trivialBound second).not_ge big

theorem compression_scale (base root middle high entry effective : ℝ)
    (basePos : 0 < base) (baseUpper : base ≤ middle) (order : middle ≤ high)
    (rootPos : 0 ≤ root) (rootUpper : root ≤ 1) (entryPos : 0 ≤ entry)
    (compressed : effective*(8/17)*(15/17) ≤
      max (8/17*min entry (1/2)*weight middle) (weight high/2)) :
    base*root*effective ≤ max (17/30*(1-middle)^2) (289/240*root*(1-high)^2) ∧
    base*root*effective ≤ max (17/15*entry*(1-middle)^2) (289/240*(1-high)^2) := by
  have midPos : 0 < middle := by linarith
  have highPos : 0 < high := by linarith
  have bound (value : ℝ) (above : base ≤ value) : base*weight value ≤ (1-value)^2 := by
    unfold weight
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < value)]
    exact (mul_le_mul_of_nonneg_right above (sq_nonneg _)).trans_eq (mul_comm _ _)
  rcases le_max_iff.mp compressed with first | second
  · have midWeight : 0 ≤ weight middle := by unfold weight; positivity
    have scaled : base*root*weight middle ≤ (1-middle)^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right basePos.le rootUpper) midWeight).trans
        (bound middle baseUpper)
    have compare (factor : ℝ) (above : min entry (1/2) ≤ factor) (pos : 0 ≤ factor) :
        base*root*effective ≤ 17/15*factor*(1-middle)^2 := by
      have step : effective ≤ 17/15*factor*weight middle := by
        linarith only [first, mul_le_mul_of_nonneg_right above midWeight]
      linarith only [mul_le_mul_of_nonneg_left step (mul_nonneg basePos.le rootPos),
        mul_le_mul_of_nonneg_left scaled pos]
    constructor <;> apply le_trans _ (le_max_left _ _)
    · linarith only [compare (1/2) (min_le_right _ _) (by norm_num)]
    · exact compare entry (min_le_left _ _) entryPos
  · have scaled : base*root*effective ≤ 289/240*root*(1-high)^2 := by
      linarith only [mul_le_mul_of_nonneg_left second (mul_nonneg basePos.le rootPos),
        mul_le_mul_of_nonneg_left (bound high (baseUpper.trans order)) rootPos]
    refine ⟨scaled.trans (le_max_right _ _), le_trans ?_ (le_max_right _ _)⟩
    linarith only [scaled, mul_le_mul_of_nonneg_right rootUpper (sq_nonneg (1-high))]

theorem nonamp_scale (base root high effective : ℝ) (pos : 0 < base)
    (order : base ≤ high) (rootPos : 0 ≤ root) (square : root^2 = high) (loss : high ≤ 1)
    (nonneg : 0 ≤ effective) (upper : effective ≤ 1) :
    base*root*effective ≤ base ∧ (base*root*effective)^2 ≤ high^3 := by
  have small : base*root*effective ≤ base*root :=
    mul_le_of_le_one_right (by positivity) upper
  constructor
  · exact small.trans (mul_le_of_le_one_right pos.le (by nlinarith))
  · calc
      _ ≤ (high*root)^2 := pow_le_pow_left₀ (by positivity)
        (small.trans (mul_le_mul_of_nonneg_right order rootPos)) 2
      _ = high^3 := by rw [mul_pow, square]; ring

theorem amplified_scale (low middle high effectiveSq : ℝ) (pos : 0 < low)
    (order : low ≤ middle) (highPos : 0 ≤ high) (loss : high ≤ 1)
    (nonneg : 0 ≤ effectiveSq) (upper : effectiveSq ≤ 1+gain middle) :
    low*middle*high*effectiveSq ≤ low*high*(1-2*middle)^2 ∧
    low*middle*high*effectiveSq ≤ high*peak middle ∧
    low*middle*high*effectiveSq ≤ middle^2*effectiveSq := by
  have midPos : 0 < middle := by linarith
  have first : low*middle*high*effectiveSq ≤ low*high*(1-2*middle)^2 := by
    apply (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ low*middle*high)).trans_eq
    unfold gain; field_simp; ring
  refine ⟨first, ?_, mul_le_mul_of_nonneg_right ?_ nonneg⟩
  · unfold peak
    linarith only [first, mul_le_mul_of_nonneg_right order
      (show 0 ≤ high*(1-2*middle)^2 by positivity)]
  · exact (mul_le_of_le_one_right (by positivity) loss).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right order midPos.le)

theorem comparison (amplitude : ℝ) (pos : 0 ≤ amplitude) (bound : amplitude < 0.272) :
    amplitude^2 < (272/1000)^2 ∧ amplitude^2 < 2/27 := by
  have strict : amplitude^2 < (272/1000)^2 := by nlinarith
  exact ⟨strict, strict.trans (by norm_num)⟩

theorem weighted_decreases (low high : ℝ) (lower : 1/4 < low) (order : low ≤ high)
    (upper : high ≤ 1) :
    (1-high)^3/(high*(4*high-1)) ≤ (1-low)^3/(low*(4*low-1)) := by
  have pos : 0 < low*(4*low-1) := mul_pos (by linarith) (by linarith)
  have denom : low*(4*low-1) ≤ high*(4*high-1) :=
    mul_le_mul order (by linarith) (by linarith) (by linarith)
  exact (div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr upper) 3) pos denom).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 3) pos.le)

theorem normal_amplified (first second third betaSq success : ℝ)
    (firstPos : 0 ≤ first) (firstSmall : first ≤ 1/4) (secondPos : 0 ≤ second)
    (loss : second ≤ 1) (thirdPos : 0 < third) (thirdSmall : third < 1/4)
    (betaBound : betaSq ≤ 1+gain third) (scale : success ≤ first*second*third*betaSq)
    (projected : 1/4 < second → 4*second*success ≤ first*third*(1-second)^4) :
    success ≤ 1/16 := by
  by_cases small : second ≤ 1/4
  · have beta : third*betaSq ≤ 1 := by
      have identity : third*(1+gain third) = (1-2*third)^2 := by
        unfold gain; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left betaBound thirdPos.le]
    linarith only [scale, mul_le_mul_of_nonneg_left beta (mul_nonneg firstPos secondPos),
      mul_le_mul firstSmall small secondPos (by norm_num : (0:ℝ) ≤ 1/4)]
  · have productBound : first*third ≤ 1/4*(1/4) :=
      mul_le_mul firstSmall thirdSmall.le thirdPos.le (by norm_num)
    have fourth : (1-second)^4 ≤ (3/4 : ℝ)^4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have bound := mul_le_mul productBound fourth (by positivity) (by norm_num)
    by_contra! bad
    nlinarith [projected (lt_of_not_ge small)]

theorem gain_threshold (middle effectiveSq : ℝ) (pos : 0 < middle) (loss : middle ≤ 1)
    (amp : 1 < effectiveSq) (inputBound : effectiveSq-1 ≤ max 0 (gain middle)) :
    middle < 1/4 ∧ effectiveSq ≤ 1+gain middle := by
  rcases le_max_iff.mp inputBound with impossible | bound
  · linarith
  constructor
  · by_contra! large
    linarith [(gain_bound middle middle pos le_rfl loss).2.1 large]
  · linarith

theorem row_penalty (entry coupling : ℝ) (pos : 0 ≤ entry)
    (rowNorm : entry^2+coupling^2 ≤ 1) :
    entry*coupling ≤ min entry (1/2) ∧ coupling^2 ≤ 1-entry^2 := by
  have small : coupling ≤ 1 := by nlinarith [sq_nonneg entry]
  exact ⟨le_min (mul_le_of_le_one_right pos small) (by nlinarith [sq_nonneg (entry-coupling)]),
    by linarith⟩

theorem spill_bound (low middle high root base ratio effective entry : ℝ)
    (pos : 0 < low) (order : low ≤ middle) (ordered : middle ≤ high) (loss : high < 1)
    (rootPos : 0 ≤ root) (square : root^2 = high)
    (basePos : 0 < base) (ratioLower : 1 ≤ ratio)
    (lowEq : low = base/ratio) (middleEq : middle = base*ratio)
    (nonneg : 0 ≤ effective) (entryPos : 0 ≤ entry)
    (traceBound : 4*effective ≤ weight low + weight middle + weight high)
    (compressed : effective*(8/17)*(15/17) ≤
      max (8/17*min entry (1/2)*weight middle) (weight high/2))
    (inputBound : effective^2-1 ≤ max 0 (gain middle))
    (refined : 1 < effective → 0.9 < high → effective^2 ≤ 1+gain middle*(1-entry^2)) :
    (base*root*effective)^2 < (272/1000)^2 ∧ (base*root*effective)^2 < 2/27 := by
  have baseUpper : base ≤ middle := by nlinarith
  obtain ⟨weak, strong⟩ := compression_scale base root middle high entry effective basePos
    baseUpper ordered rootPos (by nlinarith) entryPos compressed
  apply comparison _ (by positivity)
  by_cases small : effective ≤ 1
  · obtain ⟨scale, trivialBound⟩ := nonamp_scale base root high effective basePos
      (baseUpper.trans ordered) rootPos square loss.le nonneg small
    apply nonamplified low middle high root base ratio _ pos order ordered loss rootPos square
      basePos ratioLower lowEq middleEq scale trivialBound weak
    linarith only [mul_le_mul_of_nonneg_left traceBound (mul_nonneg basePos.le rootPos)]
  have big : 1 < effective := lt_of_not_ge small
  obtain ⟨cut, upper⟩ := gain_threshold middle (effective^2) (by linarith) (by linarith)
    (by nlinarith) inputBound
  obtain ⟨_, peakLimit, scale⟩ := amplified_scale low middle high (effective^2) pos order
    (by linarith) loss.le (sq_nonneg _) upper
  have identity : (base*root*effective)^2 = low*middle*high*effective^2 := by
    have ratioPos : 0 < ratio := by linarith
    rw [lowEq, middleEq, mul_pow, mul_pow, square]
    field_simp
  apply amplified_uniform middle high entry _ (by linarith) cut ordered loss.le
    (identity.trans_le peakLimit) _ strong
  exact fun large => (identity.trans_le scale).trans
    (mul_le_mul_of_nonneg_left (refined big large) (sq_nonneg _))

#print axioms spill_bound
#print axioms projected_bound
#print axioms normal_bound
#print axioms small_amplitude
#print axioms constants
#print axioms phase_bound
#print axioms weight_decreases
#print axioms gain_bound
#print axioms peak_bound
#print axioms amplified_strict
#print axioms amplified_uniform
#print axioms high_split
#print axioms middle_cut
#print axioms absorption
#print axioms rectangle_identity
#print axioms rectangle_monotone
#print axioms rectangle_endpoint
#print axioms nonamplified
#print axioms compression_scale
#print axioms nonamp_scale
#print axioms amplified_scale
#print axioms comparison
#print axioms weighted_decreases
#print axioms normal_amplified
#print axioms gain_threshold
#print axioms row_penalty
