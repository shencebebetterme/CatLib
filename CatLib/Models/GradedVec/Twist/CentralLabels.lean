/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:33:46 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.LagrangianRealization
public import CatLib.FusionCategory.Pointed.NormalizedPresentation

/-! # The central labels of a braided functor out of a pointed category -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
universe u v
variable {E B G k : Type u} [CommGroup E] [CommGroup B] [Group G] [Field k]
  {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω} (a : cocycles E kˣ)
local instance braid : BraidedCategory (Vec a) := twistedBraiding a.property

local notation "L" => GradedVec.line k
local notation "V" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)

theorem central_labels (F : Vec a ⥤ Z) [F.Monoidal] :
    ∃ f : E →* CentralLine h, ∀ x, Nonempty (F.obj (L x) ≅ (f x).obj) := by
  have inv (x : E) : IsTensorInvertible (F.obj (L x)) :=
    (pointed a.val.1 (Laws.pentagon a.property) (L x) (inferInstanceAs (Simple (L x)))).map F
  choose f e using fun x => CentralLine.exists_of_invertible _ (inv x)
  have m (x y : E) : f (x*y) = f x * f y := by
    let i : (show Vec a from L x) ⊗ (show Vec a from L y) ≅ (L (x*y)) :=
      lineTensorIso k x y
    exact (f (x*y)).eq_of_iso ((e _).some.symm ≪≫ F.mapIso i.symm ≪≫
      (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso (e x).some (e y).some ≪≫
      (f x).tensorIso (f y))
  exact ⟨MonoidHom.mk' f m,e⟩

theorem label_scalar [IsMulCommutative G] (F : Vec a ⥤ Z) [F.Braided] [F.Additive] [F.Linear k]
    (x : E) (P : CentralLine h) (e : F.obj (L x) ≅ P.obj) :
    P.c P.z = a.val.2 x x := by
  let X : Vec a := L x
  have self : (β_ (F.obj X) (F.obj X)).hom = (a.val.2 x x : k) • 𝟙 _ := by
    apply (cancel_mono (Functor.LaxMonoidal.μ F X X)).mp
    rw [← Functor.LaxBraided.braided,self_line,F.map_smul,F.map_id,Linear.comp_smul,
      Category.comp_id,Linear.smul_comp,Category.id_comp]
  symm
  apply P.self_scalar
  apply (cancel_epi (e.hom ⊗ₘ e.hom)).mp
  rw [BraidedCategory.braiding_naturality,self,Linear.smul_comp,Category.id_comp,Linear.comp_smul,Category.comp_id]

theorem factorDegree (p : E →* B) (sur : Function.Surjective p)
    (f : E →* G) (onto : Function.Surjective f) (eq : ∀ x, f x = 1 ↔ p x = 1) :
    ∃ i : B ≃* G, ∀ x, i (p x) = f x := by
  obtain ⟨r,hr⟩ := sur.hasRightInverse
  let t : {g : E →* G // p.ker ≤ g.ker} := ⟨f, fun x => (eq x).mpr⟩
  let i := p.liftOfRightInverse r hr t
  have d (x : E) : i (p x) = f x := p.liftOfRightInverse_comp_apply r hr t x
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_one _).mpr
    intro b
    obtain ⟨x,rfl⟩ := sur b
    rw [d]
    exact (eq x).mp
  have onto' : Function.Surjective i := fun g =>
    let ⟨x,e⟩ := onto g
    ⟨p x,(d x).trans e⟩
  exact ⟨MulEquiv.ofBijective i ⟨inj,onto'⟩,d⟩

theorem quotient_of_labels (F : Vec a ⥤ Z) [F.Braided] [F.Additive] [F.Linear k]
    (p : E →* B) (n : IsNormalizedAssociator ω)
    (f : E →* CentralLine h) (e : ∀ x, Nonempty (F.obj (L x) ≅ (f x).obj))
    (i : B ≃* G) (d : ∀ x, i (p x) = (f x).z) :
    QuotientTwist p (fun x => a.val.2 x x) (fun x y z => ω (i x) (i y) (i z)) := by
  let : IsMulCommutative G := isMulCommutative_iff.mpr (by
    intro x y
    obtain ⟨u,rfl⟩ := i.surjective x
    obtain ⟨v,rfl⟩ := i.surjective y
    rw [← map_mul,← map_mul,mul_comm])
  let w : cocycles (CentralLine h) kˣ := ⟨(_, _),CentralLine.laws h⟩
  refine ⟨h.comap i.toMonoidHom,n.comap i.toMonoidHom,fun x b => (f x).c (i b),?_,?_⟩
  · simp only [d]
    exact (pull f w).property
  · intro x
    simp only [d]
    exact label_scalar a F x _ (e x).some

end CatLib.AbelianThreeCocycle
