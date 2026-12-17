/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:49:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointedFrame

/-! # Closing simple summands under a half-braiding

Transporting a map from a simple object past an invertible object is
well-defined up to an isomorphism of the source. The half-braiding
hexagon combines two transports into a single transport.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Frame
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] {X A B D U V : C}

def Through (b : HalfBraiding X) (U : C) (f : A ⟶ X) (g : B ⟶ X) : Prop :=
  ∃ e : A ⊗ U ≅ U ⊗ B, f ▷ U ≫ (b.β U).hom = e.hom ≫ U ◁ g

variable {b : HalfBraiding X} {f : A ⟶ X} {g : B ⟶ X} {h : D ⟶ X}

theorem Through.tensor (t : Through b U f g) (s : Through b V g h) :
    Through b (U ⊗ V) f h := by
  obtain ⟨e,he⟩ := t
  obtain ⟨d,hd⟩ := s
  refine ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso e V ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso U d ≪≫ (α_ _ _ _).symm,?_⟩
  rw [b.monoidal,associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,
    he,comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,hd,whiskerLeft_comp,Category.assoc,
    associator_inv_naturality_right]
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Category.assoc]

theorem Through.change (t : Through b U f g) (d : V ≅ U) : Through b V f g := by
  obtain ⟨e,he⟩ := t
  refine ⟨whiskerLeftIso A d ≪≫ e ≪≫ whiskerRightIso d.symm B,?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Category.assoc]
  rw [← whisker_exchange d.inv g,← Category.assoc e.hom,← he,Category.assoc,
    ← b.naturality d.inv,← whisker_exchange_assoc f d.inv,
    ← Category.assoc,← whiskerLeft_comp,d.hom_inv_id,whiskerLeft_id,Category.id_comp]

theorem Through.unique (t : Through b U f g) (s : Through b U f h)
    (inv : IsTensorInvertible U) : ∃ e : B ≅ D, g = e.hom ≫ h := by
  obtain ⟨e,he⟩ := t
  obtain ⟨d,hd⟩ := s
  let := inv.isEquivalence_tensorLeft
  let F := tensorLeft U
  refine ⟨F.preimageIso (e.symm ≪≫ d),F.map_injective ?_⟩
  rw [Functor.map_comp,Functor.preimageIso_hom,Functor.map_preimage]
  change U ◁ g = (e.inv ≫ d.hom) ≫ U ◁ h
  rw [Category.assoc,← hd,he,e.inv_hom_id_assoc]

theorem exists_through (b : HalfBraiding X) (f : A ⟶ X) [Simple A] (U : C)
    (inv : IsTensorInvertible U) :
    ∃ B : {Y : C // Simple Y}, ∃ g : B.val ⟶ X, Through b U f g := by
  let := inv.isEquivalence_tensorLeft
  let := inv.isEquivalence_tensorRight
  let F := tensorLeft U
  let B := F.inv.obj (A ⊗ U)
  let : Simple (A ⊗ U) := simple_obj (tensorRight U) A
  let e : A ⊗ U ≅ U ⊗ B := (F.asEquivalence.counitIso.app _).symm
  let u : F.obj B ⟶ F.obj X := e.inv ≫ f ▷ U ≫ (b.β U).hom
  refine ⟨⟨B,simple_obj F.inv _⟩,F.preimage u,e,?_⟩
  change _ = e.hom ≫ F.map (F.preimage u)
  rw [Functor.map_preimage]
  exact (e.hom_inv_id_assoc _).symm

/-- Enlarge the family once, using one transport for each simple class.
The resulting family is closed under every simple transport. -/
theorem closed_frame (pt : IsPointedTensorCategory (C := C)) (b : HalfBraiding X) :
    ∃ F : Frame X, ∀ i (U : C) [Simple U], ∃ j, Through b U (F.inc i) (F.inc j) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨F⟩ := exists_frame X
  let E := Fintype.equivFin (SimpleClass C)
  choose T t ht using fun (p : F.I × Fin (Fintype.card (SimpleClass C))) =>
    exists_through b (F.inc p.1) (E.symm p.2).rep (pt _ inferInstance)
  let K : Frame X := {
    I := F.I ⊕ (F.I × Fin (Fintype.card (SimpleClass C)))
    obj := Sum.elim F.obj (fun p => (T p).val)
    simple := by rintro (i|p); exact F.simple i; exact (T p).property
    inc := Sum.rec F.inc t
    proj := Sum.rec F.proj (fun _ => 0)
    total := by
      rw [Fintype.sum_sum_type]
      change ∑ i, F.proj i ≫ F.inc i + ∑ p, (0 : X ⟶ (T p).val) ≫ t p = _
      simp [F.total] }
  have close (i : F.I) (U : C) [Simple U] : Through b U (F.inc i) (t (i,E (SimpleClass.of U))) :=
    (ht (i,E (SimpleClass.of U))).change ((SimpleClass.repOfIso U).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (E.symm_apply_apply _).symm))
  refine ⟨K,?_⟩
  rintro (i|⟨i,k⟩) U s
  · exact ⟨Sum.inr (i,E (SimpleClass.of U)),close i U⟩
  · let : Simple (T (i,k)).val := (T (i,k)).property
    let : Simple ((E.symm k).rep ⊗ U) := by
      let := (pt (E.symm k).rep inferInstance).isEquivalence_tensorLeft
      exact simple_obj (tensorLeft (E.symm k).rep) U
    obtain ⟨D,g,r⟩ := exists_through b (t (i,k)) U (pt U s)
    obtain ⟨e,he⟩ := ((ht (i,k)).tensor r).unique (close i ((E.symm k).rep ⊗ U))
      ((pt (E.symm k).rep inferInstance).tensor (pt U s))
    obtain ⟨d,hd⟩ := r
    refine ⟨Sum.inr (i,E (SimpleClass.of ((E.symm k).rep ⊗ U))),d ≪≫ whiskerLeftIso U e,?_⟩
    rw [he,whiskerLeft_comp,← Category.assoc] at hd
    exact hd

/-- The braiding acts on pairs of summands up to source isomorphism. -/
theorem braided_frame (pt : IsPointedTensorCategory (C := C)) (b : HalfBraiding X) :
    ∃ F : Frame X, (F.tensor pt F).Carries (F.tensor pt F) (b.β X).hom := by
  obtain ⟨F,closed⟩ := closed_frame pt b
  refine ⟨F,?_⟩
  intro p
  obtain ⟨k,e,he⟩ := closed p.1 (F.obj p.2)
  refine ⟨(p.2,k),e,?_⟩
  change (F.inc p.1 ⊗ₘ F.inc p.2) ≫ _ = e.hom ≫ (F.inc p.2 ⊗ₘ F.inc k)
  rw [MonoidalCategory.tensorHom_def,Category.assoc,b.naturality,← Category.assoc,he,
    Category.assoc,whisker_exchange,MonoidalCategory.tensorHom_def]

end CatLib.Frobenius.Disk.Frame
