/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:41:26 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Survivors
public import CatLib.CategoryTheory.Linear.MinimalSummand
public import CatLib.CategoryTheory.Linear.CompletedRestriction

/-! # Every simple symmetric-group representation survives interpolation

The colorings of a row of length n include a free orbit: the bijections
with the n colors. Evaluating on that orbit gives an intertwiner to any
representation with any prescribed value at the identity coloring.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type) [Field k] (n : ℕ)

local notation "G" => Equiv.Perm (Fin n)
local notation "U" => ((Fin n → Fin n) → k)

/-- The map from the free orbit, extended by zero to noninjective colorings. -/
def orbitMap (V : FDRep k (G)) (v : V) : (U) →ₗ[k] V where
  toFun f := ∑ σ : (G), f σ • V.ρ σ v
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp only [Finset.smul_sum, Pi.smul_apply, RingHom.id_apply, smul_smul, smul_eq_mul]

theorem orbitMap_id (V : FDRep k (G)) (v : V) :
    orbitMap k n V v (Pi.single id 1) = v := by
  change ∑ σ : (G), (Pi.single id 1 : (U)) σ • V.ρ σ v = v
  rw [Finset.sum_eq_single (1 : (G))]
  · change (Pi.single id 1 : (U)) id • V.ρ 1 v = v
    rw [Pi.single_eq_same, map_one, one_smul]
    rfl
  · intro σ _ h
    have ne : (σ : Fin n → Fin n) ≠ id := fun e => h (Equiv.ext fun i => congrFun e i)
    rw [Pi.single_eq_of_ne ne, zero_smul]
  · simp

theorem orbitMap_comm (V : FDRep k (G)) (v : V) (g : (G)) (f : (U)) :
    orbitMap k n V v (colorAction k n (Fin n) g f) = V.ρ g (orbitMap k n V v f) := by
  change ∑ σ : (G), f (g.symm ∘ σ) • V.ρ σ v = V.ρ g (∑ σ : (G), f σ • V.ρ σ v)
  rw [← Equiv.sum_comp (Equiv.mulLeft g), map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have e : g.symm ∘ ⇑(g * σ) = σ := funext fun i => g.symm_apply_apply (σ i)
  rw [Equiv.coe_mulLeft, e, map_mul, map_smul]
  rfl

def colorRow : Row (n:k) := ⟨Fin n⟩

def orbitHom (V : FDRep k (G)) (v : V) : (specialize k n).obj (colorRow k n) ⟶ V where
  hom := InducedCategory.homMk (ModuleCat.ofHom (orbitMap k n V v))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext (orbitMap_comm k n V v g)

theorem exists_orbitHom (V : FDRep k (G)) [Simple V] :
    ∃ v : V, orbitHom k n V v ≠ 0 := by
  by_contra! h
  apply id_nonzero V
  apply Action.Hom.ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change v = 0
  rw [← orbitMap_id k n V v]
  exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom.hom) (h v)) (Pi.single id 1 : (U))

/-- On a row the extended functor recovers the tensor power used to define it. -/
def interpolateRow (X : Row (n:k)) :
    (interpolate k n).obj ((rows (n:k)).obj X) ≅ (specialize k n).obj X := by
  let := representationsSplit k n
  exact (AdditiveEnvelope.completeIso (specialize k n)).app X

/-- EGNO 9.12.5(iii). Every simple occurs, uniquely up to isomorphism
by `interpolate_injective`. -/
theorem exists_survivor [NeZero (Nat.card (G) : k)] (V : FDRep k (G)) [Simple V] :
    ∃ X : DeligneRep (n:k), Indecomposable X ∧ Nonempty ((interpolate k n).obj X ≅ V) := by
  obtain ⟨v,hv⟩ := exists_orbitHom k n V
  let e := interpolateRow k n (colorRow k n)
  refine exists_indecomposable_over_simple k (interpolate k n)
    (FiniteGroupRepresentations.semisimple _ _) (e.hom ≫ orbitHom k n V v) ?_
  intro h
  exact hv ((cancel_epi e.hom).mp (h.trans (comp_zero).symm))

/-- The functor is essentially surjective, including on arbitrary direct sums
of finitely many simple representations. -/
instance interpolate_essSurj [NeZero (Nat.card (G) : k)] : (interpolate k n).EssSurj where
  mem_essImage V := by
    obtain ⟨m,W,s,⟨e⟩⟩ := FiniteGroupRepresentations.semisimple k (G) V
    have part (i : Fin m) : ∃ X : DeligneRep (n:k),
        Nonempty ((interpolate k n).obj X ≅ W i) := by
      let := s i
      obtain ⟨X,_,h⟩ := exists_survivor k n (W i)
      exact ⟨X,h⟩
    choose X h using part
    exact ⟨⨁ X,⟨(interpolate k n).mapBiproduct X ≪≫
      biproduct.mapIso (fun i => (h i).some) ≪≫ e.symm⟩⟩

end CatLib.PartitionDiagram
