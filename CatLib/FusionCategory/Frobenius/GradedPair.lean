/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:37:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairPerron
public import CatLib.FusionCategory.Frobenius.OrbitExcess

/-! # Grading factors in two-label orbits

The first refinement contributes the order of the universal grading group.
Retaining it clears additional denominators in all subsequent refinements.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

local notation "γ" => fusionUniversalGrading ℂ C
local notation "M" => BalancedCover.signedCoefficient C

theorem first_piece (x : I) :
    piece C 1 x = {y | (γ).degree y = (γ).degree x} := by
  have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  ext y
  constructor
  · rintro ⟨a,ha,h⟩
    change (γ).degree y = _
    rw [(γ).mul_degree a x y h,show (γ).degree a = 1 from
      ((B).universalDegree_eq_one_iff hu a).mpr ha,one_mul]
  intro e
  obtain ⟨a,_,h⟩ := (show y ∈ orbit (B) Set.univ x by rw [full_orbit hu]; trivial)
  refine ⟨a,((B).universalDegree_eq_one_iff hu a).mp ?_,h⟩
  change (γ).degree a = 1
  apply mul_right_cancel (b := (γ).degree x)
  rw [← (γ).mul_degree a x y h,one_mul]
  exact e

theorem graded_mass (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) (n : ℕ) :
    ∃ k : ℕ, categoricalDimOfIso ℂ s = Nat.card (fusionUniversalGradingGroup ℂ C) *
      (k * weight C (n+1) x) := by
  induction n with
  | zero =>
    let := fusionUniversalGradingGroup_finite ℂ C
    let := Fintype.ofFinite (fusionUniversalGradingGroup ℂ C)
    refine ⟨1,?_⟩
    rw [Nat.card_eq_fintype_card, Nat.cast_one,one_mul,intrinsicDimension_eq_sum C s,
      ← sum_fiberwise_of_maps_to (fun i (_ : i ∈ (univ : Finset I)) => mem_univ ((γ).degree i)),
      ← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro g _
    obtain ⟨y,rfl⟩ := fusionUniversalGrading_faithful ℂ C g
    have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
    have same : weight C 1 x = weight C 1 y :=
      equal_mass (signed_weights C) hu (closed_stage (B) 0) (x := x) (y := y)
        (by change y ∈ orbit (B) Set.univ x; rw [full_orbit hu]; trivial)
    rw [same,weight,first_piece]
    rfl
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,g⟩ := refine_mass (signed_weights C) (fusionBasedRingData_isFusion ℂ).2
      (closed_stage (B) (n+1)) x
    refine ⟨k*l,?_⟩
    rw [h,weight,piece,g,Nat.cast_mul,mul_assoc (k : ℂ)]
    rfl

theorem of_graded_ratio (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (ne : x ≠ y)
    (pair : piece C (n+1) x = {x,y})
    (hi : IsIntegral ℤ ((Nat.card (fusionUniversalGradingGroup ℂ C) : ℂ) * (d y / d x))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  let m := Nat.card (fusionUniversalGradingGroup ℂ C)
  obtain ⟨k,hk⟩ := graded_mass s x n
  have w : IsIntegral ℤ (weight C (n+1) x) := IsIntegral.sum _ fun i _ => (dim_integral C i).pow 2
  have h : IsIntegral ℤ ((m : ℂ)^2 * (weight C (n+1) x / d x^2)) := by
    have eq : weight C (n+1) x = d x^2 + d y^2 := by
      rw [weight,mass,pair,sum_filter]
      rw [← add_sum_erase _ _ (mem_univ x),
        sum_eq_single_of_mem y (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
      · simp
      intro j hj h
      simp [h,(mem_erase.mp hj).1]
    rw [eq,add_div,div_self (pow_ne_zero _ ((signed_weights C).nonzero x)),mul_add,
      mul_one,← div_pow,← mul_pow]
    exact ((isIntegral_natCast m).pow 2).add (hi.pow 2)
  rw [hk,norm_eq C s]
  have ar (u v z t : ℂ) : (u * (v*z))^2 / t = v^2 * (z * (u^2 * (z/t))) := by ring
  rw [ar]
  exact ((isIntegral_natCast k).pow 2).mul (w.mul h)


/-- The signed off-diagonal entry can be cleared using the grading
order, independently of the mass of the unit orbit. -/
theorem pair_graded_quotient (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C (n+1) x = {x,y}) (ha : a ∈ (B).upperCentralSeries (n+1))
    (nb : M a x y ≠ 0)
    (clear : M a x y ∣ (Nat.card (fusionUniversalGradingGroup ℂ C) : ℤ) *
      (M a y y - M a x x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨t,ht⟩ := clear
  have r := (two_label_equation ne pair ha).2
  rw [← Int.cast_sub] at r
  have hi := two_label_scaled_integral nb r ht
  rw [Int.cast_natCast] at hi
  exact of_graded_ratio s ne pair hi

open Perron

/-- For even grading order, a generator of FP dimension below three can
never mix the two labels of an obstructed pair. -/
theorem pair_even_scalar (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (ha : a ∈ (B).upperCentralSeries (n+1)) (small : f a < 3) :
    ActsByCopies C x a := by
  intro j occ
  have h : j ∈ piece C (n+1) x := ⟨a,ha,occ⟩
  rw [pair] at h
  rcases (show j = x ∨ j = y from h) with r | r
  · exact r
  have ob := pair_obstruction_of_failure s (n+1) x fail
  have b := ((pair_crossing ne pair ob ha (r ▸ occ)).resolve_left small.not_ge).2
  have nz : M a x y ≠ 0 := by intro z; simp [z] at b
  exfalso
  apply fail
  apply pair_graded_quotient s ne pair ha nz
  apply dvd_mul_of_dvd_left
  obtain ⟨k,hk⟩ := even
  rw [hk,Nat.cast_add]
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp b with e | e
  · exact ⟨k,by rw [e]; ring⟩
  · exact ⟨-(k : ℤ),by rw [e]; ring⟩

/-- A generating set of FP dimensions strictly below three suffices on
two-label orbits at every positive stage when the grading order is even. -/
theorem pair_even_generators (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    {G : Set I} (inside : G ⊆ (B).upperCentralSeries (n+1))
    (gen : (B).upperCentralSeries (n+1) ⊆ (B).Generated G)
    (small : ∀ a ∈ G, f a < 3) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  have sub : G ⊆ {i | (scalarActors C x).mem i} := by
    intro a ha
    exact ⟨pair_even_scalar s even ne pair fail (inside ha) (small a ha),
      pair_even_scalar s even ne pair fail ((closed_stage (B) (n+1)).dual (inside ha))
        (by rw [f_dual]; exact small a ha)⟩
  obtain ⟨a,ha,h⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
  exact ne (((B).generated_subset (closed_labels (scalarActors C x)) sub (gen ha)).1 y h).symm

private theorem pair_denominator (X Y t p q b : ℕ)
    (hx : 0 < X) (hy : 0 < Y) (hb : 0 < b)
    (r : t*X = p*X + b*Y) (s : t*Y = b*X + q*Y) :
    ∃ u v : ℕ, 0 < u ∧ u^2 ≤ t ∧ u * Y = v * X := by
  obtain ⟨u,v,cop,h,k⟩ := Nat.exists_coprime X Y
  have hg : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hx
  have hu : 0 < u := (Nat.pos_of_mul_pos_right (h ▸ hx : 0 < u * Nat.gcd X Y))
  have hv : 0 < v := (Nat.pos_of_mul_pos_right (k ▸ hy : 0 < v * Nat.gcd X Y))
  have r' : t*u = p*u + b*v := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [add_mul,mul_assoc,mul_assoc,mul_assoc,← h,← k,r]
  have s' : t*v = b*u + q*v := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [add_mul,mul_assoc,mul_assoc,mul_assoc,← h,← k,s]
  have ub : u ∣ b := cop.dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_right (dvd_mul_left u p)).mpr (by rw [← r']; exact dvd_mul_left _ _))
  have vb : v ∣ b := cop.symm.dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (dvd_mul_left v q)).mpr (by rw [← s']; exact dvd_mul_left _ _))
  have le := Nat.le_of_dvd hb (cop.mul_dvd_of_dvd_of_dvd ub vb)
  refine ⟨u,v,hu,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hv
    rw [s',sq,mul_assoc,mul_comm u (u*v)]
    exact (Nat.mul_le_mul_right _ le).trans (Nat.le_add_right _ _)
  · calc
      _ = u * (v * Nat.gcd X Y) := by rw [← k]
      _ = _ := by rw [mul_left_comm,← h]

/-- If the FP dimensions are integers, a mixing actor has dimension at least
the square of the reduced denominator of the ratio. In even grading order
denominators one and two are both absorbed. -/
theorem pair_integral_bound (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    (int : IsIntegralFusion (C := C) ℂ)
    {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (ha : a ∈ (B).upperCentralSeries (n+1)) (mix : (B).Occurs a x y) :
    9 ≤ f a := by
  by_contra! small
  have nat (i : I) : ∃ z : ℕ, 0 < z ∧ f i = z := by
    obtain ⟨z,h⟩ := int i.rep
    change f i = z at h
    have hz : 0 < z := by exact_mod_cast (h ▸ pos i : (0 : ℝ) < z)
    exact ⟨z.toNat,by omega,by rw [h,← Int.cast_natCast,Int.toNat_of_nonneg hz.le]⟩
  obtain ⟨X,hx,ex⟩ := nat x
  obtain ⟨Y,hy,ey⟩ := nat y
  obtain ⟨t,_,et⟩ := nat a
  have r := pair_row x y ne pair a ha
  have pair' : piece C (n+1) y = {y,x} := by
    have hy : y ∈ piece C (n+1) x := ⟨a,ha,mix⟩
    rw [(piece_eq_iff _ _ _).mpr hy,pair,Set.pair_comm]
  have r' := pair_row y x ne.symm pair' (fusionDualClass ℂ a)
    ((closed_stage (B) (n+1)).dual ha)
  rw [f_dual,dual,dual,add_comm] at r'
  simp only [N,ex,ey,et] at r r'
  have bpos : 0 < fusionMultiplicity ℂ a.rep x.rep y.rep :=
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp mix : N a x y ≠ 0))
  obtain ⟨u,v,hu,le,eq⟩ := pair_denominator X Y t (fusionMultiplicity ℂ a.rep x.rep x.rep)
    (fusionMultiplicity ℂ a.rep y.rep y.rep) _ hx hy bpos (by exact_mod_cast r) (by exact_mod_cast r')
  have ht : t < 9 := by exact_mod_cast (et ▸ small : (t : ℝ) < 9)
  have uu : u ≤ 2 := by nlinarith
  have dvd : u ∣ Nat.card (fusionUniversalGradingGroup ℂ C) := by
    have uv : u ∣ 2 := by interval_cases u <;> decide
    exact uv.trans (even_iff_two_dvd.mp even)
  obtain ⟨w,hw⟩ := dvd
  have pu := pseudoUnitary_of_weaklyIntegral int.isWeaklyIntegral
  apply fail
  apply of_graded_ratio s ne pair
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have ratio : ((Nat.card (fusionUniversalGradingGroup ℂ C) : ℂ) * ((Y : ℂ)/X)) =
      ((w*v : ℕ) : ℂ) := by
    have e : Nat.card (fusionUniversalGradingGroup ℂ C) * Y = w*v*X := by
      rw [hw,mul_comm u w,mul_assoc,eq,mul_assoc]
    rw [← mul_div_assoc,div_eq_iff (by exact_mod_cast hx.ne' : (X : ℂ) ≠ 0)]
    exact_mod_cast e
  change fusionFPDim ℂ x.rep = X at ex
  change fusionFPDim ℂ y.rep = Y at ey
  rw [mul_pow,div_pow,← norm_eq C s,← norm_eq C s,squaredNorm_eq_fpDim_sq pu,
    squaredNorm_eq_fpDim_sq pu,ex,ey,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ← div_pow,← mul_pow,ratio]
  exact (isIntegral_natCast _).pow 2

/-- Necessary conditions on every positive stage for a two-label
counterexample with universal grading of order two. -/
def EvenPairObstruction (x : I) : Prop :=
  ∀ n y, x ≠ y → piece C (n+1) x = {x,y} → ∀ a ∈ (B).upperCentralSeries (n+1),
    ((B).Occurs a x y → 3 ≤ f a) ∧
    (IsIntegralFusion (C := C) ℂ → (B).Occurs a x y → 9 ≤ f a) ∧
    (M a x y ≠ 0 → ¬ M a x y ∣ 2 * (M a y y - M a x x))

theorem even_pair_obstruction (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (x : I) (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    EvenPairObstruction x := by
  intro n y ne pair a ha
  constructor
  · intro occ
    by_contra! lt
    exact ne (pair_even_scalar s (by rw [two]; decide) ne pair fail ha lt y occ).symm
  constructor
  · exact fun int => pair_integral_bound s (by rw [two]; decide) int ne pair fail ha
  · intro nz dvd
    apply fail
    apply pair_graded_quotient s ne pair ha nz
    simpa only [two,Nat.cast_ofNat] using dvd

end CatLib.Frobenius.Tower
