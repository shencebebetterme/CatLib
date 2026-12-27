/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:47:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentTensorator
public import CatLib.FusionCategory.Grading.FixedExtension

/-!
# A piecewise criterion for equivalence over a fixed base

Use linear equivalences of the individual pieces with natural isomorphisms
on pairings. The only coherence tests are the tetrahedral square on three
pieces and the monoidal marking square at degree one.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits PicardMultiplication
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace PicardMultiplication
variable {P Q : PicardMultiplication k G B}
    (a : P.CoherentReassociation) (b : Q.CoherentReassociation)
    (F : ∀ g : G, (P.piece g).carrier ⥤ (Q.piece g).carrier)
    [∀ g, (F g).Additive] [∀ g, (F g).Linear k] [∀ g, (F g).IsEquivalence]
    [(foldPieces a b F).Monoidal]

instance (g : G) : ((collect a b F).F g).IsEquivalence :=
  inferInstanceAs (F g).IsEquivalence

theorem collect_monoidal :
    MonoidallyIsomorphic
      ((collect a b F).piecesComparison (collect_intertwines a b F)).equiv.functor
      (foldPieces a b F) := by
  let j := collect a b F
  let L := foldPieces a b F
  let R := (j.piecesComparison (collect_intertwines a b F)).equiv.functor
  let i : R ≅ L := Iso.refl _
  refine ⟨i,isMonoidal_of_tensor _ fun X Y => ?_⟩
  change (j.tensorator X Y).inv ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ L X Y
  rw [Category.comp_id,id_tensorHom_id,Category.id_comp]
  have h : j.tensorator X Y = (Functor.Monoidal.μIso L X Y).symm :=
    Iso.ext (collect_tensorator a b F X Y)
  rw [h]
  rfl

theorem exists_productMap (L : a.pieces ⥤ b.pieces)
    [L.Additive] [L.Linear k] [L.IsEquivalence] [L.Monoidal]
    (degree : ∀ X : P.Homogeneous, (show Q.Homogeneous from L.obj X).degree = X.degree) :
    ∃ j : P.ProductMap Q, ∃ h : ∀ g, (j.F g).IsEquivalence, ∃ w : j.Intertwines a.val b.val,
      letI := h
      MonoidallyIsomorphic (j.piecesComparison w).equiv.functor L := by
  have fac : ∃ J : ∀ g : G, (P.piece g).carrier ⥤ (Q.piece g).carrier,
      ∃ h : ∀ g, (J g).Additive, (∀ g, (J g).Linear k) ∧ (∀ g, (J g).IsEquivalence) ∧
        (letI := h; foldPieces a b J = L) := by
    let T : P.Homogeneous ⥤ Q.Homogeneous := L
    let : T.Additive := inferInstanceAs L.Additive
    let : T.Linear k := inferInstanceAs (L.Linear k)
    let : T.IsEquivalence := inferInstanceAs L.IsEquivalence
    exact ⟨OrthogonalSum.restrict T degree,inferInstance,inferInstance,inferInstance,
      OrthogonalSum.fold_restrict T degree⟩
  obtain ⟨J,h,l,e,rfl⟩ := fac
  exact ⟨collect a b J,inferInstance,collect_intertwines a b J,collect_monoidal a b J⟩

end PicardMultiplication

namespace FusionGrading.FixedExtension
variable (X Y : FixedExtension k G B)

/-- Linear component equivalences with product tensorators satisfying
the triple-product square and an identification of the neutral marking. -/
def Componentwise : Prop :=
  ∃ j : X.2.products.ProductMap Y.2.products, ∃ h : ∀ g, (j.F g).IsEquivalence,
    ∃ w : j.Intertwines X.2.associator.val Y.2.associator.val,
      letI := h
      MonoidallyIsomorphic (X.2.neutralFunctor ⋙ (j.piecesComparison w).equiv.functor)
        Y.2.neutralFunctor

theorem equivalent_iff_componentwise : X.Equivalent Y ↔ X.Componentwise Y := by
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨j,h,w,r⟩ := exists_productMap X.2.associator Y.2.associator p.equiv.functor p.degree
    exact ⟨j,h,w,(r.whiskerLeft X.2.neutralFunctor).trans t⟩
  · rintro ⟨j,h,w,t⟩
    exact ⟨j.piecesComparison w,t⟩

theorem realize_eq_iff_componentwise [Finite G] :
    X.realize.classOf = Y.realize.classOf ↔ X.Componentwise Y :=
  (X.realize_eq_iff Y).trans (X.equivalent_iff_componentwise Y)

end FusionGrading.FixedExtension
end CatLib
