/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:25:46 +08:00
-/
module

public import CatLib.Models.SlTwo.PieriComparison
public import CatLib.Models.SlTwo.Spherical
public import CatLib.FusionCategory.Braid.BracketComparison
public import CatLib.FusionCategory.Braid.GeneratorComparison
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-!
# Recognizing tensor and braided realizations of the type A₁ fusion table

The simple representatives of any realization give a Pieri system. The
self-pairing loop on weight one determines a label-preserving tensor
equivalence, and the two-channel bracket determines compatibility with
the braiding. The reduction to the standard universe keeps track of all
labels and the chosen generating object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The Schur generators of a fusion category in any numbering of its simple classes. -/
def SchurGenerators.ofLabels (K : Type*) [Field K] [IsAlgClosed K] {I C : Type*}
    [Category* C] [FusionCategory K C] (e : I ≃ SimpleClass C) :
    SchurGenerators K I C :=
  ofFullyFaithful K (𝟭 C) (Functor.FullyFaithful.ofFullyFaithful _)
    (fun i => (e i).rep) e (fun _ => Iso.refl _) (split_of_isAlgClosed C K)
    (IsMultifusionCategory.semisimple K)

namespace SlTwo
variable {k : ℕ} {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D] (e : Weight k ≃ SimpleClass C)
    (he : categoryTable ℂ e = table k) (f : Weight k ≃ SimpleClass D)
    (hf : categoryTable ℂ f = table k) (hk : 0 < k) {X : C} {Y : D}
    (u : X ≅ (e ⟨1,Nat.succ_lt_succ hk⟩).rep) (v : Y ≅ (f ⟨1,Nat.succ_lt_succ hk⟩).rep)

include he u in
/-- The numbered fusion table already gives the Pieri graph, for any
representative of the fundamental simple. -/
theorem pieri_of_table : Pieri (SchurGenerators.ofLabels ℂ e) X hk := by
  refine ⟨?_,⟨u.symm⟩,?_⟩
  · change Nonempty ((e 0).rep ≅ 𝟙_ C)
    rw [vacuum_label e he]
    exact ⟨fusionUnitClassRepIso ℂ⟩
  intro c b
  refine (Linear.homCongr ℂ (Iso.refl (e c).rep) (Iso.refl (e b).rep ⊗ᵢ u)).finrank_eq.trans ?_
  change categoryTable ℂ e b ⟨1,Nat.succ_lt_succ hk⟩ c = _
  rw [he, show table k b ⟨1,Nat.succ_lt_succ hk⟩ c = table k ⟨1,Nat.succ_lt_succ hk⟩ b c from fusion_comm _ _ _ _,
    fundamental_rule hk]
  split_ifs <;> omega

include he hf u v
variable [p : ExactPairing X X] [q : ExactPairing Y Y] {t : ℂ}
    (h : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C))
    (g : η_ Y Y ≫ ε_ Y Y = t • 𝟙 (𝟙_ D))

include h g

/-- A label-preserving linear tensor equivalence exists at equal loop
parameter, with no universe restriction on the two categories. -/
theorem tensor_equivalence_of_loop :
    ∃ (E : C ≌ D) (_ : E.functor.Monoidal), E.functor.Linear ℂ ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨M,cM,mM,U,lU,⟨mU⟩⟩ := FusionCategory.exists_standard_model ℂ C
  obtain ⟨N,cN,mN,V,lV,⟨mV⟩⟩ := FusionCategory.exists_standard_model ℂ D
  let := Functor.additive_of_preserves_binary_products U.functor
  let := Functor.additive_of_preserves_binary_products V.functor
  let := mapExactPairing U.functor X X
  let := mapExactPairing V.functor Y Y
  let r := pieri_of_table _ ((categoryTable_of_equivalence U e).trans he) hk
    (U.functor.mapIso u ≪≫ (SimpleClass.mapRepIso U.functor _).symm)
  let s := pieri_of_table _ ((categoryTable_of_equivalence V f).trans hf) hk
    (V.functor.mapIso v ≪≫ (SimpleClass.mapRepIso V.functor _).symm)
  have a := SelfPairing.map_loop U.functor p t h
  have b := SelfPairing.map_loop V.functor q t g
  obtain ⟨G,lG,w,_⟩ := r.equivalence_of_loop s a b
  let := Functor.additive_of_preserves_binary_products G.functor
  let := (r.monoidal_of_loop s a b G.functor w).some
  let := V.inverseMonoidal
  refine ⟨(U.trans G).trans V.symm,
    inferInstanceAs ((U.functor ⋙ G.functor) ⋙ V.inverse).Monoidal,
    inferInstanceAs (((U.functor ⋙ G.functor) ⋙ V.inverse).Linear ℂ),fun i => ?_⟩
  exact ⟨V.inverse.mapIso (G.functor.mapIso (SimpleClass.mapRepIso U.functor (e i)).symm ≪≫
    (w i).some ≪≫ SimpleClass.mapRepIso V.functor (f i)) ≪≫ (V.unitIso.app (f i).rep).symm⟩

variable [BraidedCategory C] [BraidedCategory D]

/-- The self-crossing determines the braided comparison on the fundamental
object and hence on every summand of every tensor power. -/
theorem braided_equivalence_of_bracket {A : ℂ}
    (bX : (β_ X X).hom = A • 𝟙 _ + A⁻¹ • (ε_ X X ≫ η_ X X))
    (bY : (β_ Y Y).hom = A • 𝟙 _ + A⁻¹ • (ε_ Y Y ≫ η_ Y Y)) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      ∀ i, Nonempty (E.equiv.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨E,m,l,w⟩ := tensor_equivalence_of_loop e he f hf hk u v h g
  let := Functor.additive_of_preserves_binary_products E.functor
  let : Simple Y := Simple.of_iso v
  let j := E.functor.mapIso u ≪≫ (w _).some ≪≫ v.symm
  have cross := ArtinBraid.Kauffman.preservesCrossing_of_eq E.functor j bX bY rfl
  let b : E.functor.Braided :=
    { m with braided := PreservesCrossing.of_levels E.functor (pieri_of_table e he hk u).cover cross }
  exact ⟨⟨E⟩,w⟩

end SlTwo
end CatLib
