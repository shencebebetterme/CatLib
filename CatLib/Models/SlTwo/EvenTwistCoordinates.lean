/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:39 +08:00
-/
module

public import CatLib.FusionCategory.Braid.BracketTwist
public import CatLib.Models.SlTwo.EvenChoices
public import CatLib.Modular.Transitive.EvenProfile

/-! # The orientation, twist coordinates and S-matrix of the odd adjoint form

For the high-weight generator, the unique nonvacuum channel of its
square is weight two. The Kauffman formula gives its twist as the fourth
power of the orientation. Since the order is odd, this single observable
recovers the orientation. We identify the conventional even profile,
including the sign convention on its primitive root.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter Tadpole ArtinBraid.Kauffman SU2 Transitive
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem Tadpole.Alcove.twist_second {n : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    {B : Type*} [Category.{0} B] [FusionCategory k B] [BraidedCategory B]
    (A : Alcove k n B) (hn : 0 < n) (r : RibbonStructure B) :
    twistScalar k r (A.label (Alcove.second hn)) = A.braidParameter hn ^ 4 := by
  let j := Alcove.second hn
  have p : step (Fin.last n) j ≠ 0 := (Alcove.top_channels hn j).mpr (.inr rfl)
  have t : 0 < Module.finrank k ((A.label j).rep ⟶ A.gen ⊗ A.gen) :=
    Nat.pos_of_ne_zero (fun q => p ((A.rule (Fin.last n) j).symm.trans q))
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp t
  have ne : A.label j ≠ fusionUnitClass k := by
    rw [← A.zero]
    exact A.label.injective.ne (by simp [j,Alcove.second,Fin.ext_iff])
  let := A.pairing
  rw [Alcove.braidParameter,← pow_mul]
  exact twist_nonvacuum r (A.coefficient_ne_zero hn) (A.bracket_loop hn) (A.bracket hn) ne hf

variable {ℓ : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C] [b : BraidedCategory C]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable ℓ)
    (r : RibbonStructure C)
local notation "spinOne" => (⟨1,by omega⟩ : Fin (ℓ/2+1))
local notation "z" => evenOrientation odd pos e h b

/-- Explicit link between the bracket and the observable at weight two. -/
theorem even_twist_two : twistScalar ℂ r (e spinOne) = z ^ 4 := by
  obtain ⟨σ,t⟩ := even_braided_model odd pos e h
  let P := evenModel ℓ σ
  obtain ⟨E,B,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C P.C).mp t
  let := even_unique_pivot odd e h
  rw [even_label_twist odd e P.labels h P.table_eq E r P.ribbon
    (r.map_of_unique_pivot P.ribbon E.functor), (evenOrientation_model odd pos e h P.toBraidedRealization).mp t]
  exact (Alcove.ofTable odd P.labels P.table_eq).twist_second _ P.ribbon

include odd h in
theorem even_twist_two_primitive : IsPrimitiveRoot (twistScalar ℂ r (e spinOne)) (ℓ+2) := by
  obtain ⟨σ,t⟩ := even_twists odd pos e h r
  rw [t]
  exact (twist_two_primitive odd pos).map_of_injective σ.injective

private theorem square_primitive : IsPrimitiveRoot (z ^ 2) (ℓ+2) :=
  (evenOrientation_primitive odd pos e h b).pow_of_coprime 2
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))

/-- A formula in the single weight-two twist recovers the oriented root. -/
theorem evenOrientation_of_twist :
    (twistScalar ℂ r (e spinOne)) ^ (((ℓ+3)/2)^2) = z := by
  rw [even_twist_two odd pos e h,show (4:ℕ) = 2*2 by decide,pow_mul,
    sq ((ℓ+3)/2),pow_mul,EvenRows.square_root_of_square odd (square_primitive odd pos e h),
    EvenRows.square_root_of_square odd (evenOrientation_primitive odd pos e h b)]

/-- The conventional phase (used to parameterize the inverse twist
diagonal) is the inverse square of the bracket orientation. -/
theorem even_profile_orientation :
    letI := BraidedFusionCategory.ofExisting ℂ C
    ∃ P : Profile r ℓ ((z⁻¹)^2), P.label = e := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨w,P,p⟩ := even_profile odd pos e h r
  have t := P.twist_eq spinOne
  rw [p,even_twist_two odd pos e h] at t
  change z ^ 4 = (w ^ 2)⁻¹ at t
  have u : w ^ 2 = ((z ^ 2)⁻¹) ^ 2 := by
    rw [inv_pow,← pow_mul,show 2*2 = 4 by decide,t,inv_inv]
  have a : w = z⁻¹ ^ 2 := by
    rw [inv_pow]
    exact (EvenRows.square_root_of_square odd P.primitive).symm.trans
      ((congrArg (· ^ ((ℓ+3)/2)) u).trans
        (EvenRows.square_root_of_square odd (square_primitive odd pos e h).inv))
  subst w
  exact ⟨P,p⟩

/-- All twists have the same oriented bracket normalization. -/
theorem even_twist_orientation (i : Fin (ℓ/2+1)) :
    twistScalar ℂ r (e i) = z ^ (2 * (i.val*(i.val+1))) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨P,p⟩ := even_profile_orientation odd pos e h r
  have t := P.twist_eq i
  rw [p,← pow_mul,inv_pow,inv_inv] at t
  exact t

/-- Dimensions are the odd quantum integers at the orientation. -/
theorem even_dimension_orientation (i : Fin (ℓ/2+1)) :
    ribbonSimpleDimension r (e i) = EvenRows.bracket z (2*i.val+1) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨P,p⟩ := even_profile_orientation odd pos e h r
  have t := P.dimension i
  rw [p] at t
  exact t.trans ((EvenRows.bracket_eq_of_sq_eq_sq
    ((map_pow P.σ _ 2).symm.trans P.phase_eq) (show Odd (2*i.val+1) from ⟨_,rfl⟩)).trans
      (EvenRows.bracket_inv _ _))

/-- The unnormalized S-matrix needs no choice of a Galois lift. -/
theorem even_sMatrix_orientation (i j : Fin (ℓ/2+1)) :
    r.sMatrix ℂ (e i) (e j) = EvenRows.bracket z ((2*i.val+1)*(2*j.val+1)) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := Fintype.ofEquiv _ e
  obtain ⟨P,p⟩ := even_profile_orientation odd pos e h r
  have t := P.link i j
  rw [p] at t
  have o : Odd ((2*i.val+1)*(2*j.val+1)) := Odd.mul (show Odd (2*i.val+1) from ⟨_,rfl⟩) ⟨_,rfl⟩
  exact t.trans ((EvenRows.bracket_eq_of_sq_eq_sq
    ((map_pow P.σ _ 2).symm.trans P.phase_eq) o).trans (EvenRows.bracket_inv _ _))

end CatLib.SlTwo
