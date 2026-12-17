/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:40:09 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralQuotient
public import CatLib.FusionCategory.Center.PointedPresentation

/-! # Graded presentations of the tensor category of right modules -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
  CentralCondensation Limits
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
universe u
variable {E B k : Type u} [CommGroup E] [CommGroup B] [Field k] [IsAlgClosed k]
  [Finite E] (a : cocycles E kˣ) (p : E →* B)
local notation "L" => GradedVec.line k

section
variable [BraidedCategory (Vec a)] (R : Vec a) [MonObj R]
  (et : IsConnectedEtaleAlgebraObject k R)

omit [IsAlgClosed k] in
include et in
theorem induced_labels (support : ∀ x : E, Nontrivial ((show Vec a from GradedVec.line k x) ⟶ R) ↔ p x = 1) :
    letI := et.1.1
    letI := RightModules.rigid k R et.1.2
    (∀ S : RightModules R, Simple S → ∃ x : E, Nonempty (((induction R).obj (L x)).1 ≅ S)) ∧
    (∀ x : E, Nonempty (((induction R).obj (L x)).1 ≅ 𝟙_ (RightModules R)) ↔ p x = 1) := by
  let := et.1.1
  let := RightModules.rigid k R et.1.2
  let := RightModules.fusion k R et
  let su : Simple (𝟙_ (RightModules R)) :=
    (IsMultifusionCategory.semisimple (k := k) (𝟙_ (RightModules R))).simple_of_scalar_end k
      (IsTensorCategory.unit_scalars (k := k))
  have induced_iso (x : E) (S : RightModules R) (hS : Simple S) :
      Nonempty (((induction R).obj (L x)).1 ≅ S) ↔
        Nontrivial ((show Vec a from GradedVec.line k x) ⟶ S.A) := by
    let X := ((induction R).obj (L x)).1
    have h := pointed a.val.1 (Laws.pentagon a.property) (L x) (inferInstanceAs (Simple (L x)))
    let : Simple X := ((h.map (induction R)).map (Center.forget _)).simple
    let e := (inductionForgetIso R).app (L x)
    let H := adjointHomLinearEquiv k (rightModuleMonad R).adj (L x) S
    let F : (X ⟶ S) ≃ₗ[k] ((show Vec a from GradedVec.line k x) ⟶ S.A) := (Linear.homCongr k e (Iso.refl S)).trans H.symm
    constructor
    · rintro ⟨i⟩
      have : Nontrivial (X ⟶ S) := ⟨i.hom,0,fun z =>
        Simple.not_isZero S ((IsZero.iff_id_eq_zero _).mpr (by rw [← i.inv_hom_id,z,comp_zero]))⟩
      exact F.injective.nontrivial
    · intro nt
      have := F.symm.injective.nontrivial
      obtain ⟨f,hf⟩ := exists_ne (0 : X ⟶ S)
      let := isIso_of_hom_simple hf
      exact ⟨asIso f⟩
  refine ⟨?_,fun x => (induced_iso x _ su).trans (support x)⟩
  intro S hS
  have nz : ¬ IsZero S.A := fun z =>
    Simple.not_isZero S ((IsZero.iff_id_eq_zero _).mpr (by
      apply Monad.Algebra.Hom.ext
      exact z.eq_of_src _ _))
  obtain ⟨T,t,i,mi⟩ := (LocallyFinite.finite_length (k := k) S.A).exists_simple_mono nz
  obtain ⟨x,⟨e⟩⟩ := @GradedVec.line_iso_simple k _ E T t
  refine ⟨x,(induced_iso x S hS).mpr ⟨e.hom ≫ i,0,fun h => ?_⟩⟩
  apply Simple.not_isZero T
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono i).mp
  simpa using congrArg (fun f => e.inv ≫ f) h

end

attribute [local instance] braid
variable (R : Vec a) [MonObj R] (et : IsConnectedEtaleAlgebraObject k R)
  (support : ∀ x : E, Nontrivial ((show Vec a from GradedVec.line k x) ⟶ R) ↔ p x = 1)
  {s : B → E} (hs : Function.RightInverse s p)
  {η : p.ker → p.ker → kˣ} (m : QuotientTwist.Multiplication p a.val.1 a.val.2 η)

/-- Reversing the crossing leaves the associator unchanged. -/
def reversed : cocycles E kˣ :=
  ⟨(a.val.1,fun x y => (a.val.2 y x)⁻¹),by
    have v : Laws a.val.1 a.val.2 := a.property
    refine ⟨v.pentagon,fun x y z => ?_,fun x y z => ?_⟩
    · simpa only [mul_inv, inv_inv,mul_comm,mul_left_comm,mul_assoc] using
        congrArg Inv.inv (v.hexagon_left y z x)
    · simpa only [mul_inv, inv_inv,mul_comm,mul_left_comm,mul_assoc] using
        congrArg Inv.inv (v.hexagon_right z x y)⟩

include et support m in
/-- For the tensor product using the positive crossing of the algebra past
the second module, the central lift uses the reversed crossing. -/
theorem rightModules_formula :
    letI := et.1.1
    ∃ (h : IsAssociatorCocycle (QuotientTwist.sectionFormula hs a.val.1
        (fun x y => (a.val.2 y x)⁻¹) η))
      (T : RightModules R ≌ TwistedGradedVec _ h), T.functor.Linear k ∧ Nonempty T.functor.Monoidal := by
  let := et.1.1
  let := RightModules.rigid k R et.1.2
  let := RightModules.fusion k R et
  let J := induction R
  let br := inductionBraided R
  let add := inductionAdditive k R
  let scalar := inductionLinear k R
  have n : QuotientTwist.Multiplication p (reversed a).val.1 (reversed a).val.2 η :=
    ⟨m.assoc,fun l r => by
      change _ = (a.val.2 r l)⁻¹
      rw [← m.comm,inv_div]⟩
  obtain ⟨dom,ker⟩ := induced_labels a p R et support
  let br' : @Functor.Braided (Vec (reversed a)) _ _ (braid (reversed a)) _ _ _ _ J :=
    { br.toMonoidal with braided := br.braided }
  exact central_formula (reversed a) J p hs n dom ker

include et support m in
/-- For the negative tensor product the central lift uses the original crossing. -/
theorem rightModules_negative_formula :
    letI := et.1.1
    let comm := RightModules.commutative_reverse R
    letI := reverseBraiding (Vec a)
    letI := comm
    ∃ (h : IsAssociatorCocycle (QuotientTwist.sectionFormula hs a.val.1 a.val.2 η))
      (T : RightModules R ≌ TwistedGradedVec _ h), T.functor.Linear k ∧ Nonempty T.functor.Monoidal := by
  let := et.1.1
  let comm := RightModules.commutative_reverse R
  let := reverseBraiding (Vec a)
  let := comm
  have rev : IsConnectedEtaleAlgebraObject k R := ⟨⟨comm,et.1.2⟩,et.2⟩
  let := RightModules.rigid k R rev.1.2
  let := RightModules.fusion k R rev
  let J := induction R
  let br := inductionBraided R
  let add := inductionAdditive k R
  let scalar := inductionLinear k R
  obtain ⟨dom,ker⟩ := induced_labels a p R rev support
  exact central_formula a J p hs m dom ker

end CatLib.AbelianThreeCocycle
