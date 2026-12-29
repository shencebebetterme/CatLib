/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:15:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SymmetricTensorDefect

/-! # Alternating parts and character ambiguity of tensor comparisons -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {F H : C ⥤ D} [F.Monoidal] [H.Monoidal]

/-- Two natural isomorphisms between the same tensor functors have the
same alternating tensor defect on every pair of commuting lines. -/
theorem TensorDefect.ratio {X Y : C} {e f : F ≅ H} {a b r s : kˣ}
    (h : TensorDefect e X Y a) (h' : TensorDefect e Y X b)
    (m : TensorDefect f X Y r) (m' : TensorDefect f Y X s)
    (x : IsTensorInvertible X) (y : IsTensorInvertible Y) (i : X ⊗ Y ≅ Y ⊗ X) :
    a / b = r / s := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := (x.map F).simple
  let := (y.map F).simple
  let := ((x.tensor y).map F).simple
  let := ((x.tensor y).map H).simple
  let := ((y.tensor x).map H).simple
  obtain ⟨u,hu⟩ := exists_unit_smul_iso (split_of_isAlgClosed D k (F.obj X)) (f.app X) (e.app X)
  obtain ⟨v,hv⟩ := exists_unit_smul_iso (split_of_isAlgClosed D k (F.obj Y)) (f.app Y) (e.app Y)
  obtain ⟨w,hw⟩ := exists_unit_smul_iso (split_of_isAlgClosed D k (F.obj (X ⊗ Y)))
    (f.app (X ⊗ Y)) (e.app (X ⊗ Y))
  have t := m.scalar_unique (h.rescale hu hv hw) (id_nonzero _)
  have t' := m'.scalar_unique (h'.rescale hv hu
    (scalar_app_of_iso (a := w) (f := f) (e := e) hw i.symm)) (id_nonzero _)
  rw [t,t',mul_comm v u,div_div_div_cancel_right,mul_div_mul_right_eq_div]

/-- On a pointed source, two monoidal comparisons differ by an ordinary
character of the group of simple objects. -/
theorem TensorCategory.IsGroupOfSimples.character_ratio (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {F H : C ⥤ D} [F.Monoidal] [H.Monoidal] {G : Type*} [Group G] {x : G → C}
    (hx : TensorCategory.IsGroupOfSimples x) (e f : F ≅ H)
    [e.hom.IsMonoidal] [f.hom.IsMonoidal] :
    ∃ r : G →* kˣ, ∀ a, f.hom.app (x a) = (r a : k) • e.hom.app (x a) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have inv (a) := hx.isPointed _ (hx.simple a)
  let (a : G) : Simple (F.obj (x a)) := ((inv a).map F).simple
  choose r p using fun a => exists_unit_smul_iso (split_of_isAlgClosed D k (F.obj (x a)))
    (f.app (x a)) (e.app (x a))
  refine ⟨MonoidHom.mk' r ?_,p⟩
  intro a b
  let := (((inv a).tensor (inv b)).map H).simple
  have t := ((TensorDefect.one (k := k) e (x a) (x b)).rescale (f := f)
    (p a) (p b) (scalar_app_of_iso (a := r (a*b)) (e := e) (f := f) (p (a*b))
      (hx.tensor_iso a b).some)).scalar_unique (TensorDefect.one f _ _) (id_nonzero _)
  simpa only [one_mul] using div_eq_one.mp t

end CatLib
