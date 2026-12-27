/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Extension
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite


namespace PartialSimplex

variable {N : ℕ} {U : (Δ[N] : SSet.{max u b c}).Subcomplex} (g : (U : SSet) ⟶ D.nerve)

/-- The partial simplex of a map out of a subcomplex. -/
def ofHom : PartialSimplex D (Fin (N + 1)) where
  Mem {m} f := SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋m⦌) f ∈ U.obj (op ⦋m⦌)
  mem_comp {_ _ _} h hf := U.map (SimplexCategory.mkHom h).op hf
  simplex {m} f hf := g.app (op ⦋m⦌) ⟨SSet.stdSimplex.objMk f, hf⟩
  simplex_comp {m _} f hf h :=
    NatTrans.naturality_apply g (SimplexCategory.mkHom h).op
      (⟨SSet.stdSimplex.objMk f, hf⟩ : (U : SSet).obj (op ⦋m⦌))

/-- U simplex that extends the partial simplex extends the map. -/
theorem ι_comp_symm_eq_of_extends {x : D.Simplex (Fin (N + 1))}
    (hx : (ofHom g).Extends x) :
    U.ι ≫ SSet.yonedaEquiv.symm (x : D.nerve.obj (op ⦋N⦌)) = g := by
  ext ⟨m⟩ ⟨s, hs⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objMk_bijective.2 s
  exact hx (n := m.len) f hs

variable {n : ℕ} {i : Fin (n + 2)}
  (h : (Λ[n + 1, i] : SSet.{max u b c}) ⟶ D.nerve)

theorem mem_ofHom_horn_iff {m : ℕ} (f : Fin (m + 1) →o Fin (n + 2)) :
    (ofHom h).Mem f ↔ ∃ j : Fin (n + 2), j ≠ i ∧ ∀ s, f s ≠ j := by
  change SSet.stdSimplex.objMk (n := ⦋n + 1⦌) (m := op ⦋m⦌) f ∈ (SSet.horn (n + 1) i).obj _ ↔ _
  rw [SSet.mem_horn_iff_notMem_range]
  simp only [Set.mem_range, not_exists, exists_prop]
  rfl

theorem hasVertices_ofHom_horn (hn : 1 ≤ n) : (ofHom h).HasVertices := fun a =>
  (mem_ofHom_horn_iff h _).2 <| by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, j ∉ ({i, a} : Finset (Fin (n + 2))) :=
      Finset.exists_mem_notMem_of_card_lt_card (by
        have := Finset.card_le_two (a := i) (b := a)
        rw [Finset.card_fin]
        omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j, hj.1, fun _ => fun e => hj.2 e.symm⟩

end PartialSimplex

end CatLib.CategoricalGroup
