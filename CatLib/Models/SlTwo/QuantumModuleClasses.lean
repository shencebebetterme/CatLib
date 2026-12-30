/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:51:18 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.Models.SlTwo.PrincipalQuotient
public import CatLib.Models.SlTwo.ModuleClasses
public import CatLib.FusionCategory.Finiteness.ModuleRestriction

/-! # ADE module categories of the quantum trace quotient

Restriction along the inverse tensor comparison keeps the module
category fixed. Under this restriction the action of spin one half
identifies with the action of the two-dimensional tilting module.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl.Principal
open CategoryTheory MonoidalCategory MonoidalLeftAction SlTwo SemisimpleModuleModel
open scoped MonoidalLeftAction
attribute [local instance] SemisimpleModuleModel.nonzero SemisimpleModuleModel.finiteAbelian
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

universe u v
variable {ℓ : ℕ} [NeZero ℓ]
local notation "E" => su2 (principal_primitive ℓ)
local notation "X" => SU2.line ℓ (Fin.mk 1 (Nat.lt_succ_of_le (NeZero.pos ℓ)))

section Actions
variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (Tilting.Quotient (principal ℓ)) M]

/-- The two actions have identical multiplicities on the same simple objects. -/
theorem spinHalf_multiplicity (i j : SimpleClass M) :
    letI := RestrictAction.action (E).inverse M
    Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) =
      Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep) :=
  (Linear.homCongr ℂ (Iso.refl j.rep)
    ((actionRight (Tilting.Quotient (principal ℓ)) i.rep).mapIso (inverseSpinHalfIso ℓ))).finrank_eq

variable [LinearModuleCategory (Tilting.Quotient (principal ℓ)) M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := Tilting.Quotient (principal ℓ)) (M := M))

include ss irr in
/-- The projected two-dimensional module acts by an ADE graph of Coxeter number ℓ+2. -/
theorem ade_moduleGraph : IsADEModuleGraph M (standard ℓ) (ℓ+2) := by
  let := RestrictAction.action (E).inverse M
  let := RestrictAction.linear (M := M) (E).inverse ℂ
  obtain ⟨G,e,d,m⟩ := SU2.ade_moduleGraph (NeZero.pos ℓ) M ss
    (RestrictAction.indecomposable (E).inverse ss irr)
  refine ⟨G,e,d,fun i j => ?_⟩
  rw [← spinHalf_multiplicity (ℓ := ℓ)]
  exact m i j

variable {N : Type*} [Category* N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction (Tilting.Quotient (principal ℓ)) N]
    [LinearModuleCategory (Tilting.Quotient (principal ℓ)) N ℂ]
    [FiniteAbelianCategory ℂ N] [Nonempty (SimpleClass N)]
    (tt : ∀ m : N, IsFiniteSemisimple m)
    (jrr : IsIndecomposableSemisimpleAction (C := Tilting.Quotient (principal ℓ)) (M := N))

omit [Nonempty (SimpleClass M)] [Nonempty (SimpleClass N)] in
include ss tt in
/-- The action of the standard two-dimensional module determines a
finite semisimple action up to equivalence. No hypothesis on the
number of components, including nonvanishing, is needed. -/
theorem module_equiv_iff_standard :
    Nonempty (ModuleEquivalence (Tilting.Quotient (principal ℓ)) M N) ↔
      ∃ e : SimpleClass M ≃ SimpleClass N, ∀ i j,
        moduleActionMatrix ℂ (standard ℓ) (e j) (e i) = moduleActionMatrix ℂ (standard ℓ) j i := by
  let := RestrictAction.action (E).inverse M
  let := RestrictAction.action (E).inverse N
  let := RestrictAction.linear (M := M) (E).inverse ℂ
  let := RestrictAction.linear (M := N) (E).inverse ℂ
  refine (RestrictAction.equivalent_iff (M := M) (N := N) (E).inverse).symm.trans ?_
  refine ((SU2.data ℓ).module_equiv_iff_spinHalf (NeZero.pos ℓ) ss tt).trans ?_
  change (∃ e : SimpleClass M ≃ SimpleClass N, ∀ i j,
    moduleActionMatrix ℂ X (e j) (e i) = moduleActionMatrix ℂ X j i) ↔ _
  simp only [moduleActionMatrix,spinHalf_multiplicity (ℓ := ℓ)]

omit [Nonempty (SimpleClass M)] [Nonempty (SimpleClass N)] in
include ss tt in
/-- The graph criterion for any choice of adjacency labels. -/
theorem module_equiv_iff_graph_iso {G : RootedGraph.{u}} {H : RootedGraph.{v}}
    (a : SimpleClass M ≃ G.V) (b : SimpleClass N ≃ H.V)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep)) :
    Nonempty (ModuleEquivalence (Tilting.Quotient (principal ℓ)) M N) ↔ G.UnrootedIso H := by
  exact (module_equiv_iff_standard ss tt).trans
    (RootedGraph.unrootedIso_iff_action ℂ a b (standard ℓ) ga gb).symm

include ss irr tt jrr

/-- Rank detects equivalence, even for modules with different universes. -/
theorem module_equiv_iff_rank :
    Nonempty (ModuleEquivalence (Tilting.Quotient (principal ℓ)) M N) ↔
      Nat.card (SimpleClass M) = Nat.card (SimpleClass N) := by
  let := RestrictAction.action (E).inverse M
  let := RestrictAction.action (E).inverse N
  let := RestrictAction.linear (M := M) (E).inverse ℂ
  let := RestrictAction.linear (M := N) (E).inverse ℂ
  exact (RestrictAction.equivalent_iff (M := M) (N := N) (E).inverse).symm.trans
    (SU2.module_equiv_iff_rank (NeZero.pos ℓ) ss
      (RestrictAction.indecomposable (E).inverse ss irr) tt
      (RestrictAction.indecomposable (E).inverse tt jrr))

end Actions

variable (ℓ)

/-- The actual module classes of the quantum quotient, indexed by ADE rank. -/
def moduleClassesEquiv :
    Quotient (moduleSetoid.{1} ℂ (Tilting.Quotient (principal ℓ))) ≃ {r // SU2.IsModuleRank ℓ r} :=
  (restrictClassesEquiv ℂ (E).inverse).trans (SU2.moduleClassesEquiv (NeZero.pos ℓ))

@[simp] theorem moduleClassesEquiv_mk
    (M : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ))) :
    (moduleClassesEquiv ℓ (Quotient.mk _ M)).val = Nat.card (SimpleClass M.carrier) := rfl

theorem module_classifiedBy_rank :
    ClassifiedBy (moduleSetoid.{1} ℂ (Tilting.Quotient (principal ℓ)))
      (fun M => Nat.card (SimpleClass M.carrier)) (SU2.IsModuleRank ℓ) :=
  ClassifiedBy.ofEquiv (moduleClassesEquiv ℓ) (moduleClassesEquiv_mk ℓ)

/-- The small model universe captures actions in arbitrary universes. -/
theorem module_representative {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (Tilting.Quotient (principal ℓ)) M]
    [LinearModuleCategory (Tilting.Quotient (principal ℓ)) M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := Tilting.Quotient (principal ℓ)) (M := M)) :
    ∃ N : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ)),
      Nonempty (ModuleEquivalence (Tilting.Quotient (principal ℓ)) M N.carrier) := by
  let := RestrictAction.action (E).inverse M
  let := RestrictAction.linear (M := M) (E).inverse ℂ
  have rank := SU2.module_rank (NeZero.pos ℓ) ss (RestrictAction.indecomposable (E).inverse ss irr)
  obtain ⟨N,size⟩ := ((module_classifiedBy_rank ℓ).exists_iff _).mp rank
  exact ⟨N,(module_equiv_iff_rank ss irr N.semisimple N.indecomposable).mpr size.symm⟩

/-- Each diagram at the correct height occurs, with any choice of
vertex set. The preceding equivalence criterion gives uniqueness. -/
theorem module_realization_iff (G : RootedGraph.{u}) :
    (∃ p, G.IsADEAt p (ℓ+2)) ↔
    ∃ (M : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ)))
      (e : SimpleClass M.carrier ≃ G.V), ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep) := by
  constructor
  · intro shape
    obtain ⟨M,size⟩ := ((module_classifiedBy_rank ℓ).exists_iff _).mp
      (SU2.model_ranks (NeZero.pos ℓ) shape)
    exact ⟨M,(ade_moduleGraph M.semisimple M.indecomposable).relabel
      (by have := NeZero.pos ℓ; omega) shape size⟩
  · rintro ⟨M,e,adj⟩
    exact (ade_moduleGraph M.semisimple M.indecomposable).shape_of_adjacency e adj

/-- At levels 10, 16 and 28 the extra class has the E₆, E₇ and E₈ graph,
respectively. Each is unique up to module equivalence. -/
theorem exceptional_module_exists_unique (r : ℕ)
    (hr : (ℓ = 10 ∧ r = 6) ∨ (ℓ = 16 ∧ r = 7) ∨ (ℓ = 28 ∧ r = 8)) :
    ∃ M : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ)),
      (∃ (G : RootedGraph.{1}) (e : SimpleClass M.carrier ≃ G.V),
        G.HasThreeArms 1 (r-5) ∧ ∀ i j, G.adj (e i) (e j) =
          Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep)) ∧
      ∀ N : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ)),
        Nat.card (SimpleClass N.carrier) = r →
        Nonempty (ModuleEquivalence (Tilting.Quotient (principal ℓ)) N.carrier M.carrier) := by
  obtain ⟨M,size,unique⟩ := ((module_classifiedBy_rank ℓ).exists_unique_iff r).mp
    (.inr (.inr hr))
  obtain ⟨G,e,d,adj⟩ := ade_moduleGraph M.semisimple M.indecomposable
  have card := (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact ⟨M,⟨G,e,RootedGraph.exceptional_of_rank d (card.symm.trans size)
    (by omega) (by omega),adj⟩,unique⟩

end CatLib.QuantumSL2.Weyl.Principal
