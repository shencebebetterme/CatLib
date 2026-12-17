/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:03:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndBimoduleAction
public import CatLib.FusionCategory.Frobenius.IndBimodule
public import Mathlib.RingTheory.FiniteStability

/-! # Finitely generated bimodules over the algebra of braid coinvariants

Finite generation refers to the two outside invariant actions. Finitely
many simple test objects suffice, and every finite family of generators
can be placed in a single finite middle object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
variable {P Q : Bimod (Mon.mk (total X)) (Mon.mk (total X))}

theorem noetherian_enveloping : IsNoetherianRing (enveloping X) := by
  let := finiteType_invariants_complex X
  let := Algebra.FiniteType.isNoetherianRing ℂ R
  exact Algebra.FiniteType.isNoetherianRing R (enveloping X)

/-- Bimodule maps induce linear maps over the enveloping ring. -/
def onMultiplicity (U : C) (g : P ⟶ Q) :
    LinearMap («R» := enveloping X) (S := enveloping X) (RingHom.id (enveloping X))
      (multiplicity X P U) (multiplicity X Q U) where
  toFun x := (show (J).obj U ⟶ P.X from x) ≫ g.hom
  map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
  map_smul' t x := by
    change ((show (J).obj U ⟶ P.X from x) ≫ (outer X P t).asHom) ≫ g.hom =
      ((show (J).obj U ⟶ P.X from x) ≫ g.hom) ≫ (outer X Q t).asHom
    rw [Category.assoc, outer_natural, Category.assoc]

theorem onMultiplicity_apply (U : C) (g : P ⟶ Q) (x : (J).obj U ⟶ P.X) :
    onMultiplicity X U g x = x ≫ g.hom := rfl

/-- Finite generation of the simple multiplicity spaces over the two copies of R. -/
def FiniteBimod (N : D) : Prop :=
  ∀ i : SimpleClass C, Module.Finite (enveloping X) (multiplicity X N i.rep)

theorem regular_finiteBimod : FiniteBimod X (Bimod.regular (Mon.mk B)) :=
  fun i => regular_finite X i.rep

theorem finite_of_mono (g : P ⟶ Q) [Mono g.hom] (h : FiniteBimod X Q) :
    FiniteBimod X P := by
  intro i
  let := noetherian_enveloping X
  let := h i
  apply Module.Finite.of_injective (onMultiplicity X i.rep g)
  intro a b e
  exact (cancel_mono g.hom).mp (show
    (show (J).obj i.rep ⟶ P.X from a) ≫ g.hom =
    (show (J).obj i.rep ⟶ P.X from b) ≫ g.hom from e)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian bimod_forget_createsFiniteLimits

/-- The next syzygy stays finite when the source is finite. -/
theorem finite_kernel (g : P ⟶ Q) (h : FiniteBimod X P) :
    FiniteBimod X (kernel g) := by
  let : Mono (kernel.ι g).hom :=
    inferInstanceAs (Mono ((Bimod.forget (Mon.mk B) («B» := Mon.mk B)).map (kernel.ι g)))
  exact finite_of_mono X (kernel.ι g) h

/-- Assemble a finite family of points into one point on a biproduct in C. -/
private theorem combine {I : Type} [Fintype I] (A : I → C)
    (x : ∀ i, (J).obj (A i) ⟶ P.X) :
    ∃ u : (J).obj (⨁ A) ⟶ P.X, ∀ i, (J).map (biproduct.ι A i) ≫ u = x i := by
  classical
  refine ⟨∑ j, (J).map (biproduct.π A j) ≫ x j, fun i => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, (J).map_id, Category.id_comp]
  · intro j _ h
    rw [← Functor.map_comp_assoc, biproduct.ι_π_ne A (Ne.symm h), Functor.map_zero, zero_comp]
  · simp

/-- Choose finitely many generators of every simple column. Their
combined lift presents the bimodule by a single free term. -/
theorem finite_presentation (h : FiniteBimod X P) :
    ∃ (V : C) (g : freeBimod B ((J).obj V) ⟶ P), Epi g := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  have gen (i : SimpleClass C) : ∃ (n : ℕ) (s : Fin n → multiplicity X P i.rep),
      Submodule.span (enveloping X) (Set.range s) = ⊤ := by
    let := h i
    exact Module.Finite.exists_fin
  choose n s hs using gen
  let A := fun j : Σ i, Fin (n i) => j.1.rep
  obtain ⟨u,hu⟩ := combine X (P := P) A (fun j => s j.1 j.2)
  refine ⟨⨁ A, freeBimodLift B P u, ?_⟩
  constructor
  intro Q g g' e
  have he : u ≫ g.hom = u ≫ g'.hom := by
    have eq := congrArg (freeBimodHomEquiv B _ Q) e
    rw [freeBimodHomEquiv_natural, freeBimodHomEquiv_natural] at eq
    change (freeBimodUnit B _ ≫ (freeBimodLift B P u).hom) ≫ g.hom =
      (freeBimodUnit B _ ≫ (freeBimodLift B P u).hom) ≫ g'.hom at eq
    rwa [freeBimodUnit_lift] at eq
  apply Bimod.hom_ext
  apply ind_simple_ext ℂ
  intro i x
  have eq : onMultiplicity X i.rep g = onMultiplicity X i.rep g' := by
    apply LinearMap.ext_on_range (hs i)
    intro j
    have h' := congrArg (fun t => (J).map (biproduct.ι A ⟨i,j⟩) ≫ t) he
    rw [← Category.assoc, ← Category.assoc, hu] at h'
    exact h'
  exact LinearMap.congr_fun eq x

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
