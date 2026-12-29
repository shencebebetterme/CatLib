/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:07:06 +08:00
-/
module

public import CatLib.FusionCategory.ModuleProductCriterion
public import CatLib.Models.SlTwo.QuantumModuleClasses

/-! # The ADE criterion in terms of products of module categories

Over the quantum trace quotient at the principal root, we use the product
criterion in both directions of the classification.
For the formulation allowing arbitrary module categories as factors see
`nonzero_indecomposable_iff_simpleSupport`.

See Ostrik, *Module categories, weak Hopf algebras and modular invariants*,
and quantum-topology R1015 (4934c65).
-/

@[expose] public section
namespace CatLib.QuantumSL2.Weyl.Principal

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction CatLib.ModuleDirectSum
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
universe u v
variable {ℓ : ℕ} [NeZero ℓ]
local notation "Q" => Tilting.Quotient (principal ℓ)

section
variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (Tilting.Quotient (principal ℓ)) M]
    [LinearModuleCategory (Tilting.Quotient (principal ℓ)) M ℂ] [FiniteAbelianCategory ℂ M]
    (s : ∀ m : M, IsFiniteSemisimple m) (nz : ¬ ∀ m : M, IsZero m)
    (h : IsIndecomposableModuleCategory ℂ (Tilting.Quotient (principal ℓ)) M)

include s h

include nz in
/-- The fusion graph of the projected standard module can be chosen small. -/
theorem ade_moduleGraph_of_products :
    ∃ (G : RootedGraph.{0}) (e : SimpleClass M ≃ G.V), (∃ p, G.IsADEAt p (ℓ+2)) ∧
      ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep) := by
  obtain ⟨m,hm⟩ := not_forall.mp nz
  let := (s m).nonempty_simpleClass hm
  exact (ade_moduleGraph s ((isIndecomposableModuleCategory_iff_simpleSupport ℂ s).mp h)).small

/-- The unrooted graph criterion for module equivalence with chosen
adjacency labels. The two graph tips witness nonvanishing. -/
theorem module_equiv_iff_graph_iso_of_products
    {N : Type*} [Category* N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction Q N]
    [LinearModuleCategory Q N ℂ] [FiniteAbelianCategory ℂ N]
    (t : ∀ n : N, IsFiniteSemisimple n)
    (g : IsIndecomposableModuleCategory ℂ Q N)
    {G : RootedGraph.{u}} {H : RootedGraph.{v}}
    (a : SimpleClass M ≃ G.V) (b : SimpleClass N ≃ H.V)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep)) :
    Nonempty (ModuleEquivalence Q M N) ↔ G.UnrootedIso H := by
  let : Nonempty (SimpleClass M) := ⟨a.symm G.tip⟩
  let : Nonempty (SimpleClass N) := ⟨b.symm H.tip⟩
  exact module_equiv_iff_graph_iso s ((isIndecomposableModuleCategory_iff_simpleSupport ℂ s).mp h)
    t ((isIndecomposableModuleCategory_iff_simpleSupport ℂ t).mp g) a b ga gb

end

/-- The realization of every ADE graph is nonzero and has a zero factor
in every product decomposition, even for nonadditive factors. -/
theorem module_realization_products (G : RootedGraph.{u}) (shape : ∃ p, G.IsADEAt p (ℓ+2)) :
    ∃ (M : SemisimpleModuleModel.{1} ℂ Q) (e : SimpleClass M.carrier ≃ G.V),
      (∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep)) ∧
      (¬ ∀ m : M.carrier, IsZero m) ∧
      ∀ (A B : Type 1) [Category.{0} A] [Category.{0} B]
        [MonoidalLeftAction Q A] [MonoidalLeftAction Q B]
        (F : M.carrier ⥤ A × B) [F.IsEquivalence] [F.LeftLinear Q],
          (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b) := by
  obtain ⟨M,e,w⟩ := (module_realization_iff ℓ G).mp shape
  exact ⟨M,e,w,(nonzero_indecomposable_iff_simpleSupport ℂ M.semisimple).mpr
    ⟨M.nonzero,M.indecomposable⟩⟩

end CatLib.QuantumSL2.Weyl.Principal
