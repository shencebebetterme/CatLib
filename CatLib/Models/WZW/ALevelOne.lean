module

public import CatLib.Modular.WZW.Dynkin
public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The pointed level-one models for type A

For `N = n + 1` the alcove consists of the vacuum and the `n` fundamental
weights. The class of `ωⱼ` modulo the root lattice is `j : ZMod N`. Its
twist is `exp(πi n j²/N)`, or equivalently `exp(πi j(N-j)/N)`.
An integral lift of degrees gives the crossing and the associator, including
the carry sign for even `N`. The Hopf links use positive double braidings.

This constructs the pointed models directly. Comparison with a category
of quantum tiltings or affine modules is a separate problem.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ALevelOne
open CategoryTheory MonoidalCategory Multiplicative AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false

section Labels
variable (n : ℕ) [NeZero n]

/-- Level-one Dynkin labels for `Aₙ`. -/
abbrev Label := Weight (.A n (NeZero.pos n)) 1

/-- The fundamental weight in position `i` (numbered from zero). -/
def fundamental (i : Fin n) : Label n :=
  ⟨fun j => if j = i then 1 else 0, by
    change (∑ j : Fin n, 1 * (if j = i then 1 else 0)) ≤ 1
    simp⟩

/-- At most one Dynkin coordinate can be positive at level one. -/
theorem cases_label (a : Label n) :
    a = Weight.vacuum _ _ ∨ ∃ i, a = fundamental n i := by
  by_cases h : ∀ i, a.val i = 0
  · exact Or.inl (Subtype.ext (funext h))
  obtain ⟨i, hi⟩ := not_forall.mp h
  have ha : (∑ j : Fin n, a.val j) ≤ 1 := by
    simpa only [DynkinType.level, DynkinType.comark, one_mul] using a.property
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at ha
  right
  refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
  change a.val j = if j = i then 1 else 0
  split
  · subst j; omega
  · next hj =>
    have := Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    omega

/-- The reduction of the Dynkin coordinates modulo the root lattice. -/
def residue (a : Label n) : ZMod (n+1) :=
  ∑ i : Fin n, ((i.val + 1 : ℕ) : ZMod (n+1)) * a.val i

/-- Degree zero gives the vacuum, and positive degree `j` gives the `j`th fundamental weight. -/
def fromResidue (z : ZMod (n+1)) : Label n :=
  if h : z.val = 0 then Weight.vacuum _ _
  else fundamental n ⟨z.val - 1, by have := z.val_lt; omega⟩

theorem residue_fundamental (i : Fin n) :
    residue n (fundamental n i) = ((i.val + 1 : ℕ) : ZMod (n+1)) := by
  simp [residue, fundamental]

/-- The degree of a dominant weight is the reduction of `∑ i, (i+1)*aᵢ`
modulo `n+1`. Restricted to level one it is bijective. -/
def degree : Label n ≃ ZMod (n+1) where
  toFun := residue n
  invFun := fromResidue n
  left_inv a := by
    rcases cases_label n a with rfl | ⟨i,rfl⟩
    · simp [residue, Weight.vacuum, fromResidue]
    · have hv : ((i.val + 1 : ℕ) : ZMod (n+1)).val = i.val + 1 :=
        ZMod.val_natCast_of_lt (Nat.succ_lt_succ i.isLt)
      rw [residue_fundamental, fromResidue, dite_eq_right (by omega)]
      apply congrArg (fundamental n)
      apply Fin.ext
      simp only [hv, Nat.add_sub_cancel]
  right_inv z := by
    rw [fromResidue]
    split
    · next h =>
      rw [(ZMod.val_eq_zero z).mp h]
      simp [residue, Weight.vacuum]
    · next h =>
      rw [residue_fundamental]
      dsimp only
      rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

@[simp] theorem degree_vacuum : degree n (Weight.vacuum _ _) = 0 := by
  change residue n _ = _
  simp [residue, Weight.vacuum]

@[simp] theorem degree_fundamental (i : Fin n) :
    degree n (fundamental n i) = ((i.val + 1 : ℕ) : ZMod (n+1)) := residue_fundamental n i

end Labels

section Cocycle
variable (n : ℕ)

/-- The self-crossing of degree one, `p = exp(πi n/(n+1))`. -/
def phase : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I * n / (n + 1 : ℕ))) (Complex.exp_ne_zero _)

/-- A multiple `m(n+1)` is a period when `nm` is even. -/
theorem phase_period (m : ℤ) (h : 2 ∣ (n : ℤ)*m) :
    phase n ^ (m * ((n+1 : ℕ) : ℤ)) = 1 := by
  obtain ⟨j, hj⟩ := h
  have hj' : (n : ℂ)*m = 2*j := by exact_mod_cast hj
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val, phase, Units.val_mk0, ← Complex.exp_int_mul, Units.val_one]
  rw [Int.cast_mul, Int.cast_natCast]
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  field_simp
  linear_combination hj'

/-- Use the least nonnegative representatives as lifts of cyclic degrees. -/
def lift (x : Multiplicative (ZMod (n+1))) : ℤ := x.toAdd.val

theorem carry (x y : Multiplicative (ZMod (n+1))) :
    ((n+1 : ℕ) : ℤ) ∣ lift n x + lift n y - lift n (x*y) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [lift, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
    toAdd_mul, sub_self]

/-- The crossing of degrees `x,y` is `p^(l x * l y)`. The associator is
`p^(l x * (l y + l z - l (y*z)))` for the chosen integer lift `l`. -/
def cocycle : cocycles (Multiplicative (ZMod (n+1))) ℂˣ :=
  ofCyclicLift _ (lift n) (phase n)
    (phase_period n _ (by exact_mod_cast Nat.two_dvd_mul_add_one n))
    (phase_period n 2 (dvd_mul_left _ _)) (carry n)

/-- The polarization is the Fourier pairing `exp(-2πi xy/(n+1))`. -/
theorem polarization_eq (a b : Multiplicative (ZMod (n+1))) :
    (Laws.preMetricForm (cocycle n).property).pointedS a b =
      ZMod.stdAddChar (-(a.toAdd*b.toAdd)) := by
  let c := (cocycle n).val.2
  change ((c (a*b) (a*b) / (c a a * c b b) : ℂˣ) : ℂ) = _
  dsimp only [c]
  rw [diagonal_mul (cocycle n).property, mul_div_cancel_left]
  change ((phase n ^ (lift n a * lift n b) * phase n ^ (lift n b * lift n a) : ℂˣ) : ℂ) = _
  rw [mul_comm (lift n b), ← zpow_add, ← two_mul]
  have hn : (n : ZMod (n+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ, ZMod.natCast_self]
  have he : ((((n : ℤ) * (lift n a * lift n b) : ℤ) : ZMod (n+1))) = -(a.toAdd*b.toAdd) := by
    simp only [lift, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hn, neg_one_mul]
  rw [← he, ZMod.stdAddChar_coe, Units.val_zpow_eq_zpow_val, phase, Units.val_mk0,
    ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Degree one detects the entire radical of the polarization. -/
theorem metric : (Laws.preMetricForm (cocycle n).property).IsMetric := by
  intro a h
  have e := polarization_eq n a (ofAdd 1)
  rw [PreMetricForm.pointedS, h, Units.val_one, toAdd_ofAdd, mul_one,
    ← (ZMod.stdAddChar (N := n+1)).map_zero_eq_one] at e
  exact toAdd.injective (neg_eq_zero.mp (ZMod.injective_stdAddChar e.symm))

end Cocycle

variable (n : ℕ)

/-- At even rank there is no associator correction, since the phase
already has period `n+1`. -/
theorem associator_trivial (h : Even n) : (cocycle n).val.1 = 1 := by
  have ep : phase n ^ ((n+1 : ℕ) : ℤ) = 1 := by
    simpa only [one_mul] using phase_period n 1 (by
      rw [mul_one]
      exact_mod_cast (even_iff_two_dvd.mp h))
  funext x y z
  change phase n ^ (lift n x * (lift n y + lift n z - lift n (y*z))) = 1
  obtain ⟨a, ha⟩ := carry n y z
  rw [ha, mul_left_comm, zpow_mul, ep, one_zpow]

/-- The modular category of finite `ℤ/(n+1)`-graded spaces with the above
crossing and carry associator. -/
abbrev Category := RibbonModel (cocycle n)

instance modular : ModularTensorCategory ℂ (Category n) := RibbonModel.modular _ (metric n)

variable [NeZero n]

/-- The homogeneous line attached to a Dynkin label. -/
abbrev line (a : Label n) : Category n := RibbonModel.line (cocycle n) (ofAdd (degree n a))

/-- All simple classes are accounted for by the level-one labels. -/
def labels : Label n ≃ SimpleClass (Category n) :=
  ((degree n).trans ofAdd).trans (RibbonModel.labels (cocycle n))

theorem rank : Nat.card (SimpleClass (Category n)) = n+1 := by
  rw [← Nat.card_congr (labels n), Nat.card_congr (degree n), Nat.card_eq_fintype_card, ZMod.card]

/-- The degree-zero line represents the tensor unit. -/
def vacuumIso : line n (Weight.vacuum _ _) ≅ 𝟙_ (Category n) :=
  eqToIso (congrArg (fun i => RibbonModel.line (cocycle n) (ofAdd i)) (degree_vacuum n)) ≪≫
    TwistedGradedVec.lineUnitIso _ (cocycle n).property.pentagon

/-- Tensor products of simples add degrees modulo `n+1`. -/
def tensorLines (a b : Label n) :
    line n a ⊗ line n b ≅ line n ((degree n).symm (degree n a + degree n b)) :=
  RibbonModel.tensorLines (cocycle n) (ofAdd (degree n a)) (ofAdd (degree n b)) ≪≫
    eqToIso (congrArg (fun i => RibbonModel.line (cocycle n) (ofAdd i))
      ((degree n).apply_symm_apply _).symm)

/-- The dimension of the actual intertwiner space is the cyclic fusion coefficient. -/
theorem multiplicity (a b c : Label n) :
    Module.finrank ℂ (line n c ⟶ line n a ⊗ line n b) =
      if degree n a + degree n b = degree n c then 1 else 0 :=
  RibbonModel.multiplicity (cocycle n) (ofAdd (degree n a)) (ofAdd (degree n b)) (ofAdd (degree n c))

/-- The ribbon trace on each line is one. -/
theorem trace_line (a : Label n) :
    FusionCenter.ribbonTrace ℂ (RibbonCategory.ribbon (C := Category n)) (line n a) (𝟙 _) = 1 :=
  RibbonModel.dimension (cocycle n) (line n a)

/-- On degree `j` the canonical twist is `exp(πi n j²/(n+1))`. -/
theorem twist_line (a : Label n) :
    (RibbonCategory.ribbon (C := Category n)).θ.hom.app (line n a) =
      Complex.exp (Real.pi * Complex.I * n * (degree n a).val^2 / (n+1 : ℕ)) • 𝟙 (line n a) := by
  let j := lift n (ofAdd (degree n a))
  refine (RibbonModel.twist_line (cocycle n) (ofAdd (degree n a))).trans ?_
  change ((phase n ^ (j*j) : ℂˣ) : ℂ) • 𝟙 (line n a) = _
  rw [Units.val_zpow_eq_zpow_val, phase, Units.val_mk0, ← Complex.exp_int_mul]
  apply congrArg (fun z : ℂ => Complex.exp z • 𝟙 (line n a))
  simp only [j, lift, toAdd_ofAdd, Int.cast_mul, Int.cast_natCast]
  ring

/-- The same twist in the level-one Casimir convention, with conformal
weight `j(N-j)/(2N)` for `N = n+1` and `j = (degree n a).val`. -/
theorem twist_casimir (a : Label n) :
    let j : ℂ := (degree n a).val
    let N : ℂ := (n+1 : ℕ)
    (RibbonCategory.ribbon (C := Category n)).θ.hom.app (line n a) =
      Complex.exp (Real.pi * Complex.I * j * (N-j) / N) • 𝟙 (line n a) := by
  intro j N
  rw [twist_line]
  apply congrArg (fun z : ℂ => z • 𝟙 (line n a))
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  obtain ⟨m, hm⟩ := Int.two_dvd_mul_add_one (((degree n a).val : ℤ) - 1)
  rw [sub_add_cancel] at hm
  have he : (j - 1)*j = 2*(m : ℂ) := by
    dsimp [j]
    exact_mod_cast hm
  refine ⟨m, ?_⟩
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hN : (n : ℂ) = N - 1 := by simp [N]
  change Real.pi * Complex.I * n * j^2 / N = _
  rw [hN]
  calc
    _ = Real.pi * Complex.I * j * (N-j) / N + ((j-1)*j) * (Real.pi * Complex.I) := by
      field_simp
      ring
    _ = _ := by rw [he]; ring

/-- In degree order the categorical S-matrix is the unnormalized Fourier matrix. -/
theorem sMatrix_eq (a b : Label n) :
    (RibbonCategory.ribbon (C := Category n)).sMatrix ℂ (labels n a) (labels n b) =
      ZMod.stdAddChar (-(degree n a * degree n b)) :=
  (congrFun (congrFun (RibbonModel.sMatrix_eq (cocycle n)) (ofAdd (degree n a)))
    (ofAdd (degree n b))).trans (polarization_eq _ _ _)

end CatLib.WZW.ALevelOne
