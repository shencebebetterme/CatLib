/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:10:38 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ReverseVertices
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.Models.GradedVec.Twist.Dimension

/-! # The Deligne product of twisted graded spaces with their tensor reverse -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory
open scoped TensorProduct
attribute [local instance] fusionProductCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]

omit [IsAlgClosed k] in
theorem purePairs_map_scalars {X Y : C × D} (z w : X ⟶ Y) (a b : k)
    (hz : z.1 = a • w.1) (hw : z.2 = b • w.2) :
    (purePairs k C D).map z = (a*b) • (purePairs k C D).map w := by
  let F := Mat_.embedding (LinearTensorProduct k C D)
  let U := LinearTensorProduct.exterior k C D
  change F.map (U.map z) = (a*b) • F.map (U.map w)
  rw [← F.map_smul]
  congr 1
  change z.1 ⊗ₜ[k] z.2 = (a*b) • (w.1 ⊗ₜ[k] w.2)
  rw [hz,hw,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]

end CatLib.DeligneTensorProduct
end
end

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite TwoCategory.Pointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω h
local notation "L" => basis h
open DeligneTensorProduct Functor.Monoidal Recoupling
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
variable [Finite G] [IsAlgClosed k]
local notation "Y" => inverseLine h
local notation "Q" => FusionProduct k (TwistedGradedVec ω h) (TwistedGradedVec ω h)ᴹᵒᵖ
local notation "F" => purePairs k (TwistedGradedVec ω h) (TwistedGradedVec ω h)ᴹᵒᵖ

abbrev degreePair (g : G × G) : T × (T)ᴹᵒᵖ := (L g.1,Y g.2)

local notation "P" => degreePair h

def pairVertex (a b : G × G) {d : G × G} (p : a*b = d) : P d ≅ P a ⊗ P b :=
  (asIso (vertex h a.1 b.1 (congrArg Prod.fst p))).prod
    (inverseVertex h a.2 b.2 (congrArg Prod.snd p))

abbrev productLine (g : G × G) : Q := (F).obj (P g)

local notation "X" => productLine h

def productVertex (a b : G × G) {d : G × G} (p : a*b = d) : X d ≅ X a ⊗ X b :=
  (F).mapIso (pairVertex h a b p) ≪≫ (μIso (F) (P a) (P b)).symm

omit [IsAlgClosed k] in
private theorem mapped_vertex (a b : G × G) {d : G × G} (p : a*b = d) :
    mapVertex (F) (Iso.refl (X a)) (Iso.refl (X b)) (Iso.refl (X d)) (pairVertex h a b p).hom =
      (productVertex h a b p).hom := by
  simp [mapVertex,productVertex]

theorem productVertex_assoc (a b c : G × G) :
    (productVertex h (a*b) c rfl).hom ≫ (productVertex h a b rfl).hom ▷ X c ≫
        (α_ (X a) (X b) (X c)).hom =
      (reverseProductCocycle ω a b c).val •
        ((productVertex h a (b*c) (mul_assoc a b c).symm).hom ≫ X a ◁ (productVertex h b c rfl).hom) := by
  let i (g : G × G) := Iso.refl (X g)
  let left := (pairVertex h (a*b) c rfl).hom ≫ (pairVertex h a b rfl).hom ▷ P c ≫
    (α_ (P a) (P b) (P c)).hom
  let right := (pairVertex h a (b*c) (mul_assoc a b c).symm).hom ≫ P a ◁ (pairVertex h b c rfl).hom
  have eq := purePairs_map_scalars k left right (ω a.1 b.1 c.1 : k)
    ((ω c.2⁻¹ b.2⁻¹ a.2⁻¹)⁻¹ : kˣ).val (vertex_assoc h a.1 b.1 c.1)
    (inverseVertex_assoc h a.2 b.2 c.2)
  have t : mapTree (F) (i a) (i b) (i c) (i (a*b*c)) left =
      (reverseProductCocycle ω a b c).val • mapTree (F) (i a) (i b) (i c) (i (a*b*c)) right := by
    simp only [mapTree,eq,reverseProductCocycle,div_eq_mul_inv,Units.val_mul,
      Linear.smul_comp,Linear.comp_smul]
  dsimp only [left,right] at t
  rw [mapTree_left (F) _ _ _ _ (i (a*b)),mapTree_right (F) _ _ _ _ (i (b*c))] at t
  simpa only [i,mapped_vertex] using t

def productLabels : G × G ≃ SimpleClass (Q) :=
  ((degreeClasses h).prodCongr (((Equiv.inv G).trans (degreeClasses h)).trans
    (SimpleClass.equivOfEquivalence (unmopEquiv T)).symm)).trans
      (ofFusion k (T) (T)ᴹᵒᵖ).exteriorSimpleEquiv

def productRep (a : G × G) : (productLabels h a).rep ≅ X a := by
  let j := degreeClasses h a.2⁻¹
  let e := SimpleClass.equivOfEquivalence (unmopEquiv T)
  let r := (SimpleClass.mapRepIso (unmopEquiv T).functor (e.symm j)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply j)) ≪≫ SimpleClass.repOfIso (L a.2⁻¹)
  exact pairRep k (T) (T)ᴹᵒᵖ (degreeClasses h a.1,e.symm j) ≪≫
    (F).mapIso ((SimpleClass.repOfIso (L a.1)).prod ((unmopEquiv T).inverse.mapIso r))

def productUnit : X 1 ≅ 𝟙_ (Q) := by
  let i : Y 1 ≅ 𝟙_ (T)ᴹᵒᵖ :=
    (unmopEquiv T).inverse.mapIso (eqToIso (congrArg (L) inv_one) ≪≫ lineUnitIso ω h)
  exact (F).mapIso ((lineUnitIso ω h).prod i) ≪≫ (εIso (F)).symm

/-- The enveloping category is graded by the direct square with the
difference of the two pullbacks as its associator. -/
theorem enveloping_equivalence :
    ∃ E : TwistedGradedVec (envelopingCocycle ω) h.enveloping ≌ Q,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
        ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ X a) := by
  obtain ⟨E,l,⟨m⟩,lines⟩ := PointedFusionCategory.reconstructWithVertices (X)
    (productVertex h) (productVertex_assoc h) h.reverseProduct
    (productLabels h) (productRep h) (productUnit h)
  obtain ⟨U,lin,⟨mon⟩,u⟩ := (equivalent_preserving_lines_iff h.enveloping h.reverseProduct).mpr
    ((h.enveloping.cohomologyClass_eq_iff h.reverseProduct).mpr ⟨_,h.inversion_gauge⟩)
  exact ⟨U.trans E,inferInstanceAs ((U.functor ⋙ E.functor).Linear k),⟨inferInstance⟩,
    fun a => ⟨E.functor.mapIso (u a).some ≪≫ (lines a).some⟩⟩

end CatLib.TwistedGradedVec
