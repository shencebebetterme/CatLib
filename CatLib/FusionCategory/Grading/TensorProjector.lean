/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:28:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeProjector

/-! # Tensor products of homogeneous projections

Tensoring by a homogeneous object translates a projector on the left
or on the right. For arbitrary objects this gives the convolution
formula. A finite list of the occurring left degrees suffices, even
for a nonabelian or infinite grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

theorem degreeProjector_tensor_left {X : C} {a : G} (hX : γ.component k C a X)
    (g : G) (Y : C) :
    (γ.degreeProjector g).app (X ⊗ Y) = X ◁ (γ.degreeProjector (a⁻¹ * g)).app Y := by
  refine (simpleSupportProjector_map_iff (k := k) (l := k)
    (fun i => γ.degree i = a⁻¹ * g) (fun j => γ.degree j = g) (tensorLeft X)).mpr ?_ Y
  intro i j occ
  rw [γ.tensor_support hX ((γ.component_simple_rep _ i).mpr rfl) j occ]
  exact eq_inv_mul_iff_mul_eq

theorem degreeProjector_tensor_right {Y : C} {b : G} (hY : γ.component k C b Y)
    (g : G) (X : C) :
    (γ.degreeProjector g).app (X ⊗ Y) = (γ.degreeProjector (g * b⁻¹)).app X ▷ Y := by
  refine (simpleSupportProjector_map_iff (k := k) (l := k)
    (fun i => γ.degree i = g * b⁻¹) (fun j => γ.degree j = g) (tensorRight Y)).mpr ?_ X
  intro i j occ
  rw [γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl) hY j occ]
  exact eq_mul_inv_iff_mul_eq

/-- The projector on a tensor product is the ordered convolution of
the two families of projections. Extra degrees in the list are harmless. -/
theorem degreeProjector_tensor {I : Type*} [Fintype I] (d : I ↪ G)
    (cover : ∀ i, ∃ a, γ.degree i = d a) (g : G) (X Y : C) :
    (γ.degreeProjector g).app (X ⊗ Y) =
      ∑ a, (γ.degreeProjector (d a)).app X ⊗ₘ (γ.degreeProjector ((d a)⁻¹ * g)).app Y := by
  apply Semisimple.map_ext_simple (tensorRight Y) (IsMultifusionCategory.semisimple k X)
  intro i f
  obtain ⟨a,ha⟩ := cover i
  change f ▷ Y ≫ (γ.degreeProjector g).app (X ⊗ Y) = f ▷ Y ≫ _
  refine ((γ.degreeProjector g).naturality (f ▷ Y)).trans ?_
  change (γ.degreeProjector g).app (i.rep ⊗ Y) ≫ f ▷ Y = _
  rw [Preadditive.comp_sum, Fintype.sum_eq_single a]
  · rw [γ.degreeProjector_tensor_left ((γ.component_simple_rep _ i).mpr ha),
      whiskerRight_comp_tensorHom]
    have fix : f ≫ (γ.degreeProjector (d a)).app X = f :=
      (comp_simpleSupportProjector (k := k) (fun j => γ.degree j = d a) i f).trans (ite_eq_left ha)
    rw [fix, tensorHom_def']
    rfl
  · intro b ne
    have z : f ≫ (γ.degreeProjector (d b)).app X = 0 :=
      (comp_simpleSupportProjector (k := k) (fun j => γ.degree j = d b) i f).trans
        (ite_eq_right fun hb => ne (d.injective (hb.symm.trans ha)))
    rw [whiskerRight_comp_tensorHom, z]
    simp

end CatLib.FusionGrading
