/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:04:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PrincipalGraph
public import CatLib.FusionCategory.Dimension.EffectiveGraphIndex
public import CatLib.FusionCategory.Dimension.SmallIndex
public import CatLib.TwoCategory.SplitHom

/-! # The principal graph of a dual pair in a finite-depth standard invariant

Use the two-object bicategory presentation. Even vertices are simple
endomorphisms of the starting object and odd vertices are simple arrows
to the other object. Edges count composition with the basic arrow.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (k : Type) [Field k] [IsAlgClosed k] {B : Type*} [Bicategory.{0} B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B] [HasAdjoints B] {N M : B} [SimpleObject N]
  {f : N ⟶ M} {g : M ⟶ N} {G : RootedGraph}

/-- The incidence numbers of the basic arrow. -/
def incidence (f : N ⟶ M) (i : SimpleClass (N ⟶ N)) (j : SimpleClass (N ⟶ M)) :=
  Module.finrank k (i.rep ≫ f ⟶ j.rep)

/-- No spectral or dimension assumptions are included. -/
abbrev IsPrincipal (f : N ⟶ M) (G : RootedGraph) :=
  Nonempty (G.Bipartite (incidence k f))

attribute [local instance] endRigid
variable (a : Bicategory.Adjunction f g)
include a

theorem index_of_principal (p : IsPrincipal k f G) :
    letI := endFusion k N
    (fusionFPDim k (f ≫ g) : ℂ) = G.index := by
  let := endFusion k N
  let := Comparison.action N M
  let := Comparison.linearAction N k M
  let := LocallyFiniteSemisimple.finite (k:=k) N M
  let := FiniteAbelianCategory.finite_simples (C:=N ⟶ M) (k:=k)
  let := Fintype.ofFinite (SimpleClass (N ⟶ M))
  have e := PrincipalGraph.index k (C:=N ⟶ N) f
    (fun Y => LocallyFiniteSemisimple.semisimple (k:=k) Y) (G:=G) p.some
  rw [fusionFPDim_iso k (ModuleInternalHom.isoFusionObject k (internalHomOfAdjunction a f))]
  exact e

/-- The canonical dimension is intrinsic to the principal graph. -/
theorem index_real (p : IsPrincipal k f G) :
    letI := endFusion k N
    fusionFPDim k (f ≫ g) = G.perron.r^2 := by
  let := endFusion k N
  exact Complex.ofReal_injective ((index_of_principal k a p).trans (Complex.ofReal_pow _ _).symm)

variable [CharZero k]

/-- Dimension bound for the canonical endomorphism without a chosen graph. -/
theorem canonical_small :
    letI := endFusion k N
    4 < fusionFPDim k (f ≫ g) → fusionFPDim k (f ≫ g) ≤ 4 + 10/33 →
      fusionFPDim k (f ≫ g) = 3 + 2 * Real.cos (2*Real.pi/7) ∨
      fusionFPDim k (f ≫ g) = (5+Real.sqrt 13)/2 := by
  let := endFusion k N
  let := Comparison.action N M
  let := Comparison.linearAction N k M
  let := LocallyFiniteSemisimple.finite (k:=k) N M
  let := FiniteAbelianCategory.finite_simples (C:=N ⟶ M) (k:=k)
  let := Fintype.ofFinite (SimpleClass (N ⟶ M))
  rw [fusionFPDim_iso k (ModuleInternalHom.isoFusionObject k (internalHomOfAdjunction a f))]
  exact PrincipalGraph.small_canonical k (C:=N ⟶ N) f
    (fun Y => LocallyFiniteSemisimple.semisimple (k:=k) Y)

omit a
theorem principal_tail (G : RootedGraph) (A : G.V → G.V → ℕ)
    (entries : ∀ i j, G.adj i j = A i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff A ≤ n)
    (p : IsPrincipal k f (G.tail n)) : (G.tail n).IsAD := by
  let := endFusion k N
  let := HasAdjoints.isLeftAdjoint f
  let g := Bicategory.rightAdjoint f
  let a := Bicategory.Adjunction.ofIsLeftAdjoint f
  exact (FusionCategory.effective_graph_exclusion G A entries large).resolve_right fun h =>
    h k (N ⟶ N) (f ≫ g) (index_of_principal k a p)

theorem principal_small (p : IsPrincipal k f G)
    (lo : 4 < G.perron.r^2) (hi : G.perron.r^2 ≤ 4 + 10/33) :
    G.perron.r^2 = 3 + 2 * Real.cos (2*Real.pi/7) ∨ G.perron.r^2 = (5+Real.sqrt 13)/2 := by
  let := endFusion k N
  let := HasAdjoints.isLeftAdjoint f
  let a := Bicategory.Adjunction.ofIsLeftAdjoint f
  have e := index_real k a p
  rw [← e] at lo hi ⊢
  exact canonical_small k a lo hi

end CatLib.TwoCategory
