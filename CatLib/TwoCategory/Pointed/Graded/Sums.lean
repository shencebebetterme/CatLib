/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:38:26 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Matrix

/-! # Graded direct sums

Checking the two bicategorical universal properties grade by grade gives
a direct sum for every finite family over any field. Over an algebraically
closed field, equality of graded ranks detects these sums up to equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe u w
variable {k : Type u} [Field k] {G : Type w} {ι : Type*}
  {D : ι → GradedTwoVect k G} {P : GradedTwoVect k G}

/-- A graded object sum can be built from arbitrary sums in the fibres.
The lifted projection at `g` is exactly the given projection in grade `g`. -/
def ofFibreSums (p : ∀ g, DirectSum (fun i => (D i).obj g) (P.obj g)) : DirectSum D P where
  π i g := (p g).π i
  ι₀ i g := (p g).ι₀ i
  universal Z := by
    refine {
      faithful := ⟨fun {F H a b} h => ?_⟩
      full := ⟨fun {F H} t => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
    · funext g
      exact (p g).toProductCone.hom_ext fun i => congrFun (congrFun h i) g
    · let l g := ((p g).toProductCone.existsUnique_cell (f := F g) (g := H g)
        (fun i => t i g)).exists
      exact ⟨fun g => (l g).choose, funext fun i => funext fun g => (l g).choose_spec i⟩
    · exact ⟨fun g => (p g).toProductCone.lift (fun i => F i g),
        ⟨Pi.isoMk fun i => Pi.isoMk fun g =>
          (p g).toProductCone.liftπ (fun j => F j g) i⟩⟩
  couniversal Z := by
    refine {
      faithful := ⟨fun {F H a b} h => ?_⟩
      full := ⟨fun {F H} t => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
    · funext g
      exact (p g).toCoproductCocone.hom_ext fun i => congrFun (congrFun h i) g
    · let l g := ((p g).toCoproductCocone.existsUnique_cell (f := F g) (g := H g)
        (fun i => t i g)).exists
      exact ⟨fun g => (l g).choose, funext fun i => funext fun g => (l g).choose_spec i⟩
    · exact ⟨fun g => (p g).toCoproductCocone.desc (fun i => F i g),
        ⟨Pi.isoMk fun i => Pi.isoMk fun g =>
          (p g).toCoproductCocone.ιDesc (fun j => F j g) i⟩⟩
  diagonal i := Pi.isoMk fun g => (p g).diagonal i
  offDiagonal i j h := by
    rw [IsZero.iff_id_eq_zero]
    exact funext fun g => (p g).offDiagonal i j h |>.eq_zero_of_src _

section Finite
variable {I : Type} [Finite I] (E : I → GradedTwoVect k G)

/-- The grade `g` of the direct sum is the tuple category in that grade. -/
def sum : GradedTwoVect k G := ⟨fun g => TwoVect.sum (fun i => (E i).obj g)⟩

/-- The direct sum of a finite family, with projections and inclusions in each fibre. -/
def directSum : DirectSum E (sum E) :=
  ofFibreSums (fun g => TwoVect.directSum (fun i => (E i).obj g))

theorem hasFiniteSums : HasFiniteSums (GradedTwoVect k G) :=
  fun _ F => ⟨sum F, ⟨directSum F⟩⟩

variable [Fintype I]

@[simp] theorem rank_sum (g : G) : rank (sum E) g = ∑ i, rank (E i) g :=
  TwoVect.rank_sum (fun i => (E i).obj g)

/-- Specifying a direct sum up to equivalence amounts to specifying its rank in every grade. -/
theorem directSum_iff_rank [IsAlgClosed k] (X : GradedTwoVect k G) :
    Nonempty (DirectSum E X) ↔ ∀ g, rank X g = ∑ i, rank (E i) g := by
  have h : (∀ g, rank X g = ∑ i, rank (E i) g) ↔ rank X = rank (sum E) := by
    rw [funext_iff]
    simp only [rank_sum]
  rw [h, ← equivalent_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.toProductCone.unique (directSum E).toProductCone⟩,
    fun ⟨e⟩ => ⟨(directSum E).transport e⟩⟩

end Finite
end CatLib.TwoCategory.GradedTwoVect
