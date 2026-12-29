/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:14:26 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.PointedFunctors
public import CatLib.CategoryTheory.Monoidal.TensorDefectComposition
public import CatLib.FusionCategory.Pointed.GroupRule
public import CatLib.GroupTheory.SymmetricMultiplier

/-! # Rescaling tensor comparisons on a pointed source

A simple labelling makes the tensor defects of a natural isomorphism into
a multiplier. If the labels commute, every symmetric multiplier can be
removed by a scalar change of the comparison on each simple object.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsGroupOfSimples

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  {F H : C ⥤ D} [F.Monoidal] [H.Monoidal]
  {G : Type*}

section
variable [Group G] {x : G → C} (hx : IsGroupOfSimples x) (e : F ≅ H)
include hx

theorem tensorDefects :
    ∃ j : G → G → kˣ, (∀ a b, TensorDefect e (x a) (x b) (j a b)) ∧
      ∀ a b t, j a b * j (a*b) t = j b t * j a (b*t) := by
  let := PointedFusionCategory.ofExisting k C hx.isPointed
  have inv (a : G) := hx.isPointed (x a) (hx.simple a)
  choose j hj using fun a b => exists_tensorDefect k e (inv a) (inv b)
  refine ⟨j,hj,fun a b t => ?_⟩
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let : Simple (H.obj (x a ⊗ x b ⊗ x t)) := (((inv a).tensor ((inv b).tensor (inv t))).map H).simple
  exact (hj a b).cocycle ((hj (a*b) t).of_iso (hx.tensor_iso a b).some (Iso.refl _))
    (hj b t) ((hj a (b*t)).of_iso (Iso.refl _) (hx.tensor_iso b t).some) (id_nonzero _)

variable [F.Additive] [F.Linear k] [H.Additive] [H.Linear k]

omit [F.Monoidal] [H.Monoidal] in
theorem iso_on_lines (p : ∀ a, Nonempty (F.obj (x a) ≅ H.obj (x a))) : Nonempty (F ≅ H) := by
  have q (i : SimpleClass C) : Nonempty (F.obj i.rep ≅ H.obj i.rep) := by
    obtain ⟨a,⟨t⟩⟩ := hx.exists_iso i.rep inferInstance
    exact ⟨F.mapIso t ≪≫ (p a).some ≪≫ H.mapIso t.symm⟩
  exact ⟨Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F H (fun i => (q i).some)⟩

omit [F.Monoidal] [H.Monoidal] in
theorem rescale_iso (u : G → kˣ) :
    ∃ f : F ≅ H, ∀ a, f.hom.app (x a) = (u a : k) • e.hom.app (x a) := by
  let f := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F H
    (fun i => scaleIsoByUnit (u (hx.labels.symm i)) (e.app i.rep))
  refine ⟨f,fun a => scalar_app_of_iso (X := (hx.labels a).rep) ?_ (hx.repIso a).symm⟩
  simp [f,scaleIsoByUnit]

omit [F.Linear k] [H.Additive] [H.Linear k] [IsAlgClosed k] in
theorem monoidal_on_lines (p : ∀ a b, TensorDefect e (x a) (x b) (1 : kˣ)) :
    e.hom.IsMonoidal := by
  apply isMonoidal_of_simple_pairs (IsMultifusionCategory.semisimple (k := k)) e
  intro i j
  obtain ⟨a,rfl⟩ := hx.labels.surjective i
  obtain ⟨b,rfl⟩ := hx.labels.surjective j
  simpa only [TensorDefect,Units.val_one,one_smul] using
    (p a b).of_iso (hx.repIso a) (hx.repIso b)

theorem monoidal_rescale (u : G →* kˣ) [e.hom.IsMonoidal] :
    ∃ f : F ≅ H, f.hom.IsMonoidal ∧ ∀ a, f.hom.app (x a) = (u a : k) • e.hom.app (x a) := by
  obtain ⟨f,m⟩ := hx.rescale_iso k e u
  refine ⟨f,hx.monoidal_on_lines k f ?_,m⟩
  intro a b
  simpa only [map_mul,one_mul,div_self'] using
    (TensorDefect.one (k := k) e (x a) (x b)).rescale (m a) (m b)
      (scalar_app_of_iso (m (a*b)) (hx.tensor_iso a b).some)
end

/-- This step uses only symmetry of the scalar defect. No braiding is needed. -/
theorem monoidal_of_symmetric [CommGroup G] {x : G → C} (hx : IsGroupOfSimples x)
    [F.Additive] [F.Linear k] [H.Additive] [H.Linear k]
    (e : F ≅ H) {j : G → G → kˣ}
    (hj : ∀ a b, TensorDefect e (x a) (x b) (j a b))
    (cocycle : ∀ a b t, j a b * j (a*b) t = j b t * j a (b*t))
    (symmetric : ∀ a b, j a b = j b a) : ∃ f : F ≅ H, f.hom.IsMonoidal := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨u,hu⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric j cocycle symmetric
  obtain ⟨f,m⟩ := hx.rescale_iso k e (fun a => (u a)⁻¹)
  refine ⟨f,hx.monoidal_on_lines k f ?_⟩
  intro a b
  have t := (hj a b).rescale (b := (u a)⁻¹) (c := (u b)⁻¹) (d := (u (a*b))⁻¹)
    (m a) (m b) (scalar_app_of_iso (m (a*b)) (hx.tensor_iso a b).some)
  have one : j a b * (u (a*b))⁻¹ / ((u a)⁻¹ * (u b)⁻¹) = 1 := by
    rw [hu,div_mul_eq_mul_div,mul_inv_cancel,one_div,mul_inv,div_self']
  rwa [one] at t

end CatLib.TensorCategory.IsGroupOfSimples
