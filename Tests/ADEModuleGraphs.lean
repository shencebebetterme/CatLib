/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:12 +08:00
-/
module

import CatLib.Models.SlTwo.ExtensionRealization

/-! # Regression tests for the spectral and categorical ADE theorems -/

open CatLib SlTwo CategoryTheory MonoidalCategory

example (G : RootedGraph) (b : G.perron.r < 2) :
    ∃ p h, G.IsADEAt p h := G.exists_ade_of_perron_lt_two b

example (k : ℕ) (hk : 1 ≤ k)
    (M : Type*) [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (SU2 k) M] [LinearModuleCategory (SU2 k) M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M)) :
    IsADEModuleGraph M (SU2.line k ⟨1,by omega⟩) (k+2) :=
  SU2.ade_moduleGraph hk M ss irr

#print axioms CatLib.RootedGraph.dynkin_of_eigenvalue
#print axioms CatLib.Semisimple.adjunction_weights
#print axioms CatLib.IsTensorGenerator.ade_moduleGraph
#print axioms CatLib.SlTwo.SU2.ade_moduleGraph

open MonObj
example (k : ℕ) (hk : 1 ≤ k) (A : SU2 k) [MonObj A] [IsCommMonObj A]
    (ht : (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A = 𝟙 A)
    (connected : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A) = 1) (t : A ⟶ 𝟙_ (SU2 k))
    (p : ExactPairing A A) (cap : p.evaluation' = μ[A] ≫ t)
    (ne : t ≠ 0) :
    SU2.HasExtensionGraph hk A :=
  SU2.extension_graph_of_perfect_pairing hk A ht connected t p ne cap

#print axioms CatLib.SlTwo.SU2.extension_graph_of_perfect_pairing
#print axioms CatLib.SlTwo.SU2.extension_support
#print axioms CatLib.SlTwo.SU2.extension_support_rank
#print axioms CatLib.FusionCenter.PositiveRibbon.connectedEtale_iff_exactPairing
#print axioms CatLib.FusionCenter.PositiveRibbon.connectedEtale_iff_normalized
#print axioms CatLib.SlTwo.SU2.iso_of_module_rank
#print axioms CatLib.SlTwo.SU2.vacuum_unique
#print axioms CatLib.SlTwo.SU2.Boson.rank
#print axioms CatLib.SlTwo.SU2.Boson.unique
#print axioms CatLib.SlTwo.SU2.e6_unique

example : IsConnectedEtaleAlgebraObject ℂ SU2.E6.algebra.X := SU2.E6.etale

example : Nat.card (SimpleClass (RightModules SU2.E6.algebra.X)) = 6 := SU2.E6.rank

example (A : Mon (SU2 10)) (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (r : Nat.card (SimpleClass (RightModules A.X)) = 6) : Nonempty (A ≅ SU2.E6.algebra) :=
  SU2.E6.unique A ha r

#print axioms CatLib.SlTwo.SU2.E6.graph
#print axioms CatLib.SlTwo.SU2.Boson.graph
#print axioms CatLib.SlTwo.SU2.extension_classification
#print axioms CatLib.SlTwo.SU2.mon_iso_iff_graph_iso

example (k : ℕ) (hk : 1 ≤ k) {G : RootedGraph} (shape : ∃ p, G.IsADEAt p (k+2)) :
    ∃ A : Mon (SU2 k), IsSeparableAlgebraObject A.X ∧
      Nat.card (SimpleClass (RightModules A.X)) = Fintype.card G.V := by
  obtain ⟨A,sep,_,_,_,_,e,_⟩ := SU2.module_realization hk shape
  exact ⟨A,sep,(Nat.card_congr e).trans Nat.card_eq_fintype_card⟩

example : IsSeparableAlgebraObject SU2.E7.algebra.X := SU2.E7.separable

example (i : Weight 16) : Module.finrank ℂ (SU2.line 16 i ⟶ SU2.E7.algebra.X) =
    if i.val ∈ ({0,8,16} : Finset ℕ) then 1 else 0 :=
  SU2.E7.mult i

example : Nat.card (SimpleClass (RightModules SU2.E7.algebra.X)) = 7 := SU2.E7.rank

example (r : ℕ) : SU2.IsModuleRank 16 r ↔ r = 17 ∨ r = 10 ∨ r = 7 := by
  rw [SU2.IsModuleRank,Nat.even_iff]
  omega

example (r : ℕ) : SU2.IsModuleRank 28 r ↔ r = 29 ∨ r = 16 ∨ r = 8 := by
  rw [SU2.IsModuleRank,Nat.even_iff]
  omega

#print axioms CatLib.SlTwo.SU2.E7.graph
#print axioms CatLib.SlTwo.SU2.E7.not_commutative
#print axioms CatLib.SlTwo.SU2.iso_of_induction_factor
#print axioms CatLib.IsADEModuleGraph.small
#print axioms CatLib.SlTwo.SU2.module_realization_iff
#print axioms CatLib.SlTwo.SU2.module_rank_iff
#print axioms CatLib.SlTwo.SU2.module_equiv_iff_rank
#print axioms CatLib.SlTwo.SU2.module_model
#print axioms CatLib.SlTwo.SU2.extension_realization
#print axioms CatLib.SlTwo.SU2.module_realization
#print axioms CatLib.SlTwo.SU2.module_equiv_iff_graph_iso

example (A B : Mon (SU2 28)) (ha : IsConnectedEtaleAlgebraObject ℂ A.X)
    (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (ra : Nat.card (SimpleClass (RightModules A.X)) = 8)
    (rb : Nat.card (SimpleClass (RightModules B.X)) = 8) : Nonempty (A ≅ B) :=
  SU2.mon_iso_of_module_rank ha hb (ra.trans rb.symm)

example {M N : Type*}
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [Category* N] [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
    [MonoidalLeftAction (SU2 16) M] [MonoidalLeftAction (SU2 16) N]
    [LinearModuleCategory (SU2 16) M ℂ] [LinearModuleCategory (SU2 16) N ℂ]
    [Nonempty (SimpleClass M)] [Nonempty (SimpleClass N)]
    (ss : ∀ m : M, IsFiniteSemisimple m) (tt : ∀ n : N, IsFiniteSemisimple n)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 16) (M:=M))
    (jrr : IsIndecomposableSemisimpleAction (C:=SU2 16) (M:=N))
    (a : Nat.card (SimpleClass M) = 7) (b : Nat.card (SimpleClass N) = 7) :
    Nonempty (ModuleEquivalence (SU2 16) M N) :=
  SU2.module_equiv_of_rank (by decide) ss irr tt jrr (a.trans b.symm)

#print axioms CatLib.SlTwo.RecouplingData.spinHalf_recognition
#print axioms CatLib.IsConnectedEtaleAlgebraObject.morita_iff_iso
#print axioms CatLib.SlTwo.SU2.mon_iso_of_module_rank
