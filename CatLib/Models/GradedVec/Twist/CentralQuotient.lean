/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:34:52 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralLabels
public import CatLib.GroupTheory.QuotientAssociatorFormula

/-! # Associators of pointed quotients via the central functor -/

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
attribute [local instance] braid

variable {D : Type v} [Category.{u} D] [IsAlgClosed k] [FusionCategory k D]
  (J : Vec a ⥤ Center D) [J.Braided] [J.Additive] [J.Linear k] (p : E →* B)

local notation "L" => GradedVec.line k

/-- The source labels hitting the unit determine the quotient and
the central lift determines its associator. -/
theorem central_quotient (sur : Function.Surjective p)
    (dom : ∀ S : D, Simple S → ∃ x : E, Nonempty ((J.obj (L x)).1 ≅ S))
    (ker : ∀ x, Nonempty ((J.obj (L x)).1 ≅ 𝟙_ D) ↔ p x = 1) :
    ∃ (β : B → B → B → kˣ) (t : QuotientTwist p (fun x => a.val.2 x x) β)
      (T : D ≌ TwistedGradedVec β t.cocycle), T.functor.Linear k ∧ Nonempty T.functor.Monoidal := by
  have pt : IsPointedTensorCategory (C := D) := by
    intro S hS
    obtain ⟨x,⟨e⟩⟩ := dom S hS
    have h := pointed a.val.1 (Laws.pentagon a.property) (L x) (inferInstanceAs (Simple (L x)))
    exact ((h.map J).map (Center.forget D)).of_iso e
  let := PointedFusionCategory.ofExisting k D pt
  obtain ⟨H,grp,fin,α,hα,n,U,lin,⟨mon⟩,_⟩ :=
    PointedFusionCategory.exists_normalizedPresentation (C := D) k
  let V := TwistedGradedVec α hα
  let F := J ⋙ (braidedEquivalence (k := k) U).equiv.functor
  obtain ⟨f,e⟩ := central_labels a (h := hα) F
  have lines (x : E) : Nonempty (U.functor.obj (J.obj (L x)).1 ≅ (L (f x).z)) :=
    ⟨(Center.forget V).mapIso (e x).some⟩
  let g := (CentralLine.degree hα).comp f
  have onto : Function.Surjective g := by
    intro b
    let Y : V := L b
    let : Simple Y := inferInstanceAs (Simple (L b))
    obtain ⟨x,⟨i⟩⟩ := dom (U.inverse.obj Y) (simple_obj U.inverse Y)
    have z := (lines x).some.symm ≪≫ U.functor.mapIso i ≪≫ U.counitIso.app Y
    exact ⟨x,(simpleClassEquiv k (G := H)).injective (SimpleClass.of_eq_iff.mpr ⟨z⟩)⟩
  have eq (x : E) : g x = 1 ↔ p x = 1 := by
    rw [← ker]
    let i : U.functor.obj (𝟙_ D) ≅ (L (1 : H)) :=
      (Functor.Monoidal.εIso U.functor).symm ≪≫ (lineUnitIso α hα).symm
    constructor
    · intro r
      have a' : Nonempty ((show V from L (g x)) ≅ (L (1 : H))) := by rw [r]; exact ⟨Iso.refl _⟩
      exact ⟨U.functor.preimageIso ((lines x).some ≪≫ a'.some ≪≫ i.symm)⟩
    · rintro ⟨w⟩
      exact (simpleClassEquiv k (G := H)).injective (SimpleClass.of_eq_iff.mpr
        ⟨(lines x).some.symm ≪≫ U.functor.mapIso w ≪≫ i⟩)
  obtain ⟨i,d⟩ := factorDegree p sur g onto eq
  have t := quotient_of_labels a (h := hα) F p n f e i d
  let T := regrade i hα
  let := Functor.additive_of_preserves_binary_products U.functor
  exact ⟨_,t,U.trans T,inferInstanceAs ((U.functor ⋙ T.functor).Linear k),
    ⟨inferInstanceAs ((U.functor ⋙ T.functor).Monoidal)⟩⟩

/-- With a choice of section and compatible multiplication on the kernel,
the target has the explicit associator of the section formula. -/
theorem central_formula [Finite E] {s : B → E} (hs : Function.RightInverse s p)
    {η : p.ker → p.ker → kˣ} (m : QuotientTwist.Multiplication p a.val.1 a.val.2 η)
    (dom : ∀ S : D, Simple S → ∃ x : E, Nonempty ((J.obj (L x)).1 ≅ S))
    (ker : ∀ x, Nonempty ((J.obj (L x)).1 ≅ 𝟙_ D) ↔ p x = 1) :
    ∃ (h : IsAssociatorCocycle (QuotientTwist.sectionFormula hs a.val.1 a.val.2 η))
      (T : D ≌ TwistedGradedVec _ h), T.functor.Linear k ∧ Nonempty T.functor.Monoidal := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨β,t,T,lin,⟨mon⟩⟩ := central_quotient a J p hs.surjective dom ker
  have v : Laws a.val.1 a.val.2 := a.property
  have r := QuotientTwist.formula_cocycle hs v t m
  obtain ⟨Z,⟨g⟩,l⟩ := equivalent_of_cohomologous r t.cocycle (QuotientTwist.formula_class hs v t m)
  let := Z.inverseMonoidal
  let := Functor.additive_of_preserves_binary_products Z.inverse
  let := Functor.additive_of_preserves_binary_products T.functor
  exact ⟨r,T.trans Z.symm,inferInstanceAs ((T.functor ⋙ Z.inverse).Linear k),
    ⟨inferInstanceAs ((T.functor ⋙ Z.inverse).Monoidal)⟩⟩

end CatLib.AbelianThreeCocycle
