/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:58:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.GradedComponents

/-! # Gradings from a homogeneous family

A full tensor functor whose image contains representatives of the simples
detects the grading of the target. Orthogonality in the source ensures
independence of the chosen representatives. See EGNO, *Tensor Categories*,
§4.14, and ENO, *Fusion categories and homotopy theory*, §6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical

namespace CatLib.FusionGrading
set_option backward.isDefEq.respectTransparency false

section Orthogonal
variable {C H G : Type*} [Category* C] [HasZeroMorphisms C] [Category* H] [HasZeroMorphisms H]
  (J : H ⥤ C) [J.Full] [J.PreservesZeroMorphisms] (d : H → G)
  (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)

include orth in
/-- A nonzero map between two images, even up to isomorphism, forces equal degrees. -/
theorem degree_eq_of_nonzero {X Y : H} {V W : C}
    (i : V ≅ J.obj X) (j : W ≅ J.obj Y) {f : V ⟶ W} (hf : f ≠ 0) :
    d X = d Y := by
  by_contra h
  have e := congrArg J.map (orth (J.preimage (i.inv ≫ f ≫ j.hom)) h)
  rw [J.map_preimage, J.map_zero] at e
  exact hf (by simpa using congrArg (fun a => i.hom ≫ a ≫ j.inv) e)

end Orthogonal

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
  {H G : Type*} [Category* H] [HasZeroMorphisms H] [Group G]
  (J : H ⥤ C) [J.Full] [J.PreservesZeroMorphisms] (d : H → G)
  (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)
  [MonoidalCategory H] [J.Monoidal] (mul : ∀ X Y, d (X ⊗ Y) = d X * d Y)
  (s : SimpleClass C → H) (iso : ∀ i, i.rep ≅ J.obj (s i))

/-- Transfer degrees through `J` by lifting each simple to an object `s i`.
Only fullness and preservation of zero maps are needed on morphisms. -/
def ofGenerators : FusionGrading k C G where
  degree i := d (s i)
  mul_degree i j l hn := by
    obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp hn
    exact (degree_eq_of_nonzero J d orth (iso l)
      ((iso i ⊗ᵢ iso j) ≪≫ Functor.Monoidal.μIso J _ _) hf).trans (mul _ _)

/-- All of `J X`, including any nonsimple summands, lies in degree `d X`. -/
theorem ofGenerators_component (X : H) :
    (ofGenerators (k := k) J d orth mul s iso).component k C (d X) (J.obj X) := by
  rintro i ⟨f,hf⟩
  exact degree_eq_of_nonzero J d orth (iso i) (Iso.refl _) hf

/-- The grading is characterized by the degrees of the images of the generators. -/
theorem ofGenerators_unique (γ : FusionGrading k C G)
    (h : ∀ X, γ.component k C (d X) (J.obj X)) :
    γ = ofGenerators (k := k) J d orth mul s iso := by
  have e : γ.degree = d ∘ s := funext fun i =>
    (γ.component_simple_rep _ i).mp ((γ.component k C _).prop_of_iso (iso i).symm (h (s i)))
  rcases γ with ⟨a,b⟩
  change a = _ at e
  subst a
  rfl

end CatLib.FusionGrading
