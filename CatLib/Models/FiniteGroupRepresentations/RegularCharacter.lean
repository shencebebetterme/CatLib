/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:54:25 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.Models.FiniteGroupRepresentations.GroupAlgebra
public import CatLib.HopfAlgebra.FiniteModuleRep.Equivalence
public import CatLib.CategoryTheory.FGModuleSimple
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible

/-! # The expansion of the regular character in irreducible characters -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory Limits
open scoped Classical MonoidAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Finite G]

/-- The underlying representation of a categorical simple is irreducible. -/
theorem irreducible_of_simple (X : FDRep ℂ G) [Simple X] : Representation.IsIrreducible (X.ρ : Representation ℂ G X) := by
  let F := groupAlgebraFunctor ℂ G ⋙ (FiniteModuleRep.fgEquivalence ℂ ℂ[G]).functor
  have h := (FGModuleCat.simple_iff_isSimpleModule (F.obj X)).mp (simple_obj F X)
  exact (Representation.irreducible_iff_isSimpleModule_asModule (X.ρ : Representation ℂ G X)).mpr h

private abbrev lin {X Y : FDRep ℂ G} (f : X ⟶ Y) : X →ₗ[ℂ] Y := f.hom.hom.hom

omit [Finite G] in
/-- Characters take finite biproducts to sums, even on elements outside the center. -/
theorem character_biproduct {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) (g : G) :
    (⨁ V).character g = ∑ i, (V i).character g := by
  let B := ⨁ V
  let ι' (i) := lin (biproduct.ι V i)
  let π' (i) := lin (biproduct.π V i)
  let U := Action.forget (FGModuleCat ℂ) G ⋙ (ModuleCat.isFG ℂ).ι
  have total : (∑ i, ι' i ∘ₗ π' i) = LinearMap.id := by
    have h := congrArg (fun f => (U.map f).hom) (biproduct.total (f := V))
    simp only [Functor.map_sum, ModuleCat.hom_sum] at h
    exact h
  have orth (i) : π' i ∘ₗ ι' i = LinearMap.id :=
    congrArg (fun f => (U.map f).hom) (biproduct.ι_π_self V i)
  have commute (i) : π' i ∘ₗ B.ρ g = (V i).ρ g ∘ₗ π' i :=
    congrArg (fun f => f.hom.hom) ((biproduct.π V i).comm g)
  change LinearMap.trace ℂ B (B.ρ g) = _
  calc
    _ = LinearMap.trace ℂ B (LinearMap.id ∘ₗ B.ρ g) := rfl
    _ = ∑ i, LinearMap.trace ℂ B (ι' i ∘ₗ ((V i).ρ g ∘ₗ π' i)) := by
      rw [← total]
      change LinearMap.trace ℂ B ((∑ i, ι' i ∘ₗ π' i) * B.ρ g) = _
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (by
        change (ι' i ∘ₗ π' i) ∘ₗ B.ρ g = _
        rw [LinearMap.comp_assoc,commute])
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, orth, LinearMap.comp_id]
      rfl

/-- The character of the regular representation vanishes away from the identity. -/
theorem functions_character_of_ne_one {g : G} (hg : g ≠ 1) : (functions ℂ G).character g = 0 := by
  let := Fintype.ofFinite G
  let b : Module.Basis G ℂ (functions ℂ G) := Pi.basisFun ℂ G
  have shift (i) : (functions ℂ G).ρ g (b i) = b (g*i) := leftRegular_basis ℂ G g i
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, shift, b.repr_self, Finsupp.single_apply]
  simp [hg]

/-- The regular-character identity, weighted by ordinary degrees. -/
theorem regular_character_sum [Fintype (SimpleClass (FDRep ℂ G))] {g : G} (hg : g ≠ 1) :
    ∑ i : SimpleClass (FDRep ℂ G), (Module.finrank ℂ i.rep : ℂ) * i.rep.character g = 0 := by
  let R := functions ℂ G
  let d (i : SimpleClass (FDRep ℂ G)) := Module.finrank ℂ i.rep
  let e := (semisimple ℂ G R).isoSimpleBiproduct ℂ d (fun i => by
    rw [finrank_endomorphism_simple_eq_one, mul_one, simple_hom_finrank_swap ℂ,
      (functionsHomEquiv ℂ G i.rep).finrank_eq])
  have h := congrFun (FDRep.char_iso e) g
  rw [functions_character_of_ne_one hg] at h
  change 0 = (⨁ fun j : (i : SimpleClass (FDRep ℂ G)) × Fin (d i) => j.1.rep).character g at h
  rw [character_biproduct, Fintype.sum_sigma] at h
  simpa [d] using h.symm

end CatLib.FiniteGroupRepresentations
