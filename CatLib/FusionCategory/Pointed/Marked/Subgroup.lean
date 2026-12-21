/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:24:44 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Extension

/-! # Embeddings and centralization from subgroups of invertible classes -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]

omit [CharZero k] in
theorem subgroup_embedding (p : B →* C.U) (inj : Function.Injective p) :
    ∃ (D : PointedBraidedFusion k) (u : B ≃* D.U) (j : Emb D C),
      ∀ x, mark j (u x) = p x := by
  let : Finite C.U := finiteUnits k C.carrier
  let q : quadraticForms B kˣ := ⟨fun x => scalar C (p x),
    fun x => by simp only [map_inv]; exact (Q C).inv _,fun x y z => by
      simpa only [polarization,polar,map_mul,scalar] using (Q C).polar_mul (p x) (p y) (p z)⟩
  obtain ⟨v,d⟩ := exists_cocycle q
  let M : AbelianThreeCocycle.FusionModel k := ⟨B,v⟩
  let u : B ≃* M.category.U := lines M
  have h (x : B) : scalar M.category (u x) = scalar C (p x) := (q_lines M x).trans (d x)
  let f := p.comp u.symm.toMonoidHom
  have eq (x : M.category.U) : scalar C (f x) = scalar M.category x :=
    (h _).symm.trans (congrArg _ (u.apply_symm_apply x))
  obtain ⟨j,r⟩ := exists_embedding (C := M.category) (D := C) f eq (inj.comp u.symm.injective)
  exact ⟨M.category,u,j,fun x => (DFunLike.congr_fun r (u x)).trans
    (congrArg p (u.symm_apply_apply x))⟩

omit [CharZero k] [IsAlgClosed k] in
theorem centralizes_image (j : Emb D C) (X : C.carrier)
    (h : ∀ x, Centralizes X (rep (mark j x))) (Y : D.carrier) :
    Centralizes X (j.F.obj Y) := by
  obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k Y
  let a := j.F.mapIso e ≪≫ j.F.mapBiproduct (fun i => (v i).rep)
  refine (Centralizes.biproduct_right (fun i => j.F.obj (v i).rep) ?_).of_mono_right a.hom
  intro i
  let b : j.F.obj (v i).rep ≅ rep (mark j (simpleUnits D (v i))) :=
    j.F.mapIso (fromSkeletonToSkeletonIso _).symm ≪≫
      (units_rep (C := D) (D := C) ⟨j.F⟩ (simpleUnits D (v i))).some
  exact (h _).of_mono_right b.hom

omit [CharZero k] in
theorem centralizes_images (i : Emb E C) (j : Emb D C)
    (h : ∀ x y, polarization (scalar C) (mark i x) (mark j y) = 1)
    (X : E.carrier) (Y : D.carrier) : Centralizes (i.F.obj X) (j.F.obj Y) :=
  centralizes_image j _ (fun y => (centralizes_image i _ (fun x =>
    ((centralizes_units C _ _).mpr (h x y)).symm) X).symm) Y

end CatLib.PointedBraidedFusion