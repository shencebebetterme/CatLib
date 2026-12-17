/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:55:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TensorGenerators
public import CatLib.CategoryTheory.Linear.CompletedComparison

/-! # Tensor functors and transformations from additive generators -/

@[expose] public section
noncomputable section
namespace CatLib.TensorGenerators
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal AdditiveEnvelope
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable {k : Type u} [Field k] {H C : Type (u+1)} [Category.{u} H] [Category.{u} C]
    [Preadditive H] [Preadditive C] [Linear k H] [Linear k C]
    [MonoidalCategory H] [MonoidalCategory C] [MonoidalPreadditive H] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] (J : TensorGenerators k H C)

omit [MonoidalPreadditive H] [MonoidalPreadditive C] in
theorem map_ext {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {Y : D} {a b : F.obj X ⟶ Y}
    (h : ∀ (V : H) (f : J.functor.obj V ⟶ X), F.map f ≫ a = F.map f ≫ b) : a = b := by
  obtain ⟨n,V,⟨e⟩⟩ := J.generate X
  let W := fun i => J.functor.obj (V i)
  apply (cancel_epi (F.map e.hom)).mp
  have eq : F.map (∑ i, biproduct.π W i ≫ biproduct.ι W i) = 𝟙 _ := by
    rw [biproduct.total, F.map_id]
  rw [← Category.id_comp (F.map e.hom), ← eq, F.map_sum, Preadditive.sum_comp,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [F.map_comp, Category.assoc]
    rw [← Category.assoc (F.map (biproduct.ι W i)), ← F.map_comp, h (V i),
      ← Category.assoc (F.map (biproduct.ι W i)), ← F.map_comp]

variable {D : Type (u+1)} [Category.{u} D] [Preadditive D] [HasFiniteBiproducts D]
    [MonoidalCategory D] [MonoidalPreadditive D]

section
variable (F : H ⥤ D) [F.Additive] [F.Monoidal]

/-- Extension of a tensor functor by sums. -/
def extend : C ⥤ D := J.envelope.inverse ⋙ Mat_.lift F

instance : (J.extend F).Additive := by unfold extend; infer_instance
instance [Linear k D] [F.Linear k] : (J.extend F).Linear k := by unfold extend; infer_instance

instance : (J.extend F).Monoidal := by
  let := J.envelope.inverseMonoidal
  let := liftMonoidal F
  unfold extend
  infer_instance

def restrictExtend : J.functor ⋙ J.extend F ≅ F :=
  Functor.isoWhiskerRight J.restriction.symm (J.extend F) ≪≫
    Functor.associator (Mat_.embedding H) J.envelope.functor (J.extend F) ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding H) (J.envelope.funInvIdAssoc (Mat_.lift F)) ≪≫
    singletonLiftIso F

instance : (J.restrictExtend F).hom.IsMonoidal := by
  let e := J.envelope
  let := e.inverseMonoidal
  let := liftMonoidal F
  let : (singletonLiftIso F).hom.IsMonoidal := singletonLiftIso_monoidal F
  let : (e.funInvIdAssoc (Mat_.lift F)).hom.IsMonoidal :=
    (inferInstance : NatTrans.IsMonoidal ((Functor.associator e.functor e.inverse (Mat_.lift F)).inv ≫
      Functor.whiskerRight e.unitIso.inv (Mat_.lift F) ≫ (Mat_.lift F).leftUnitor.hom))
  exact (inferInstance : NatTrans.IsMonoidal
    (Functor.whiskerRight J.restriction.inv (J.extend F) ≫
      (Functor.associator (Mat_.embedding H) e.functor (J.extend F)).hom ≫
      Functor.whiskerLeft (Mat_.embedding H) (e.funInvIdAssoc (Mat_.lift F)).hom ≫
      (singletonLiftIso F).hom))

end

variable {F G : C ⥤ D} [F.Additive] [G.Additive]

omit [MonoidalPreadditive H] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasFiniteBiproducts D] [MonoidalCategory D] [G.Additive] in
theorem nat_ext {a b : F ⟶ G} (h : ∀ x, a.app (J.functor.obj x) = b.app (J.functor.obj x)) :
    a = b := by
  ext X
  apply J.map_ext F
  intro x i
  rw [a.naturality,b.naturality,h]

omit [MonoidalPreadditive D] [MonoidalPreadditive H] [MonoidalCategory D] in
theorem extend_transformation (a : J.functor ⋙ F ⟶ J.functor ⋙ G) :
    ∃ b : F ⟶ G, ∀ x, b.app (J.functor.obj x) = a.app x := by
  let i := J.restriction
  obtain ⟨m,hm,_⟩ := existsUnique_natTrans
    (F := J.envelope.functor ⋙ F) (G := J.envelope.functor ⋙ G)
    (Functor.whiskerRight i.hom F ≫ a ≫ Functor.whiskerRight i.inv G)
  let E := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft (Mat_ H) C D).obj J.envelope.functor)
  let b := E.preimage (X := F) (Y := G) m
  refine ⟨b,fun x => ?_⟩
  have eq : b.app ((Mat_.embedding H ⋙ J.envelope.functor).obj x) =
      F.map (i.hom.app x) ≫ a.app x ≫ G.map (i.inv.app x) :=
    (NatTrans.congr_app (E.map_preimage (X := F) (Y := G) m) ((Mat_.embedding H).obj x)).trans
      (NatTrans.congr_app hm x)
  apply (cancel_epi (F.map (i.hom.app x))).mp
  rw [b.naturality,eq,Category.assoc,Category.assoc,← G.map_comp,i.inv_hom_id_app,G.map_id]
  exact congrArg (F.map (i.hom.app x) ≫ ·) (Category.comp_id (a.app x))

variable [F.Monoidal] [G.Monoidal]
omit [MonoidalPreadditive H] [MonoidalPreadditive C] [HasFiniteBiproducts D] [G.Additive] in
theorem monoidal_of_restriction (α : J.functor ⋙ F ≅ J.functor ⋙ G)
    [α.hom.IsMonoidal] (β : F ⟶ G) (e : ∀ x, β.app (J.functor.obj x) = α.hom.app x) :
    β.IsMonoidal where
  unit := unit_of_restriction α β e
  tensor X Y := by
    apply J.map_ext (F ⋙ tensorRight (F.obj Y)) (X := X)
    intro x i
    apply J.map_ext (F ⋙ tensorLeft (F.obj (J.functor.obj x))) (X := Y)
    intro y j
    change F.obj _ ◁ F.map j ≫ F.map i ▷ F.obj Y ≫ _ =
      F.obj _ ◁ F.map j ≫ F.map i ▷ F.obj Y ≫ _
    simp only [← tensorHom_def'_assoc, μ_natural_assoc, β.naturality]
    rw [← Category.assoc, tensor_of_restriction α β e x y]
    rw [Category.assoc, ← μ_natural, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, β.naturality, β.naturality]

omit [MonoidalPreadditive H] in
theorem extend_monoidal_iso (a : J.functor ⋙ F ≅ J.functor ⋙ G) [a.hom.IsMonoidal] :
    ∃ b : F ≅ G, b.hom.IsMonoidal ∧ ∀ x, b.hom.app (J.functor.obj x) = a.hom.app x := by
  obtain ⟨f,hf⟩ := J.extend_transformation (F := F) (G := G) a.hom
  obtain ⟨g,hg⟩ := J.extend_transformation (F := G) (G := F) a.inv
  refine ⟨⟨f,g,?_,?_⟩,J.monoidal_of_restriction a f hf,hf⟩
  · apply J.nat_ext
    intro x
    rw [NatTrans.comp_app,hf,hg,a.hom_inv_id_app]
    rfl
  · apply J.nat_ext
    intro x
    rw [NatTrans.comp_app,hg,hf,a.inv_hom_id_app]
    rfl

end CatLib.TensorGenerators
