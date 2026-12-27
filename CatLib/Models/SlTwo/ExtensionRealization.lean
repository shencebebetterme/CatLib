/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:32:39 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionGraphIso
public import CatLib.FusionCategory.Frobenius.DynkinIso

/-! # Realization of abstract extension graphs

Every A, even D or E₆ graph of Coxeter number `k+2` occurs with its
prescribed vertex set, after changing the labels of the simple modules.
The algebra is unique up to isomorphism. The rank-eight case at level
28 is omitted.
-/

@[expose] public section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe u

/-- Realize a prescribed adjacency matrix on all simple right modules
and characterize the algebra by this property. -/
theorem extension_realization {k : ℕ} (hk : 1 ≤ k) {G : RootedGraph.{u}}
    (shape : G.IsExtensionDiagram (k+2)) (other : k ≠ 28 ∨ Fintype.card G.V ≠ 8) :
    ∃ A : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ A.X ∧
      (∃ e : SimpleClass (RightModules A.X) ≃ G.V, ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line k ⟨1,Nat.lt_succ_of_le hk⟩ ⊙ₗ i.rep)) ∧
      ∀ B : Mon (SU2 k), IsConnectedEtaleAlgebraObject ℂ B.X →
        Nat.card (SimpleClass (RightModules B.X)) = Fintype.card G.V → Nonempty (B ≅ A) := by
  have rank : Fintype.card G.V=k+1 ∨
      (4≤k ∧ 4 ∣ k ∧ Fintype.card G.V=k/2+2) ∨ (k=10 ∧ Fintype.card G.V=6) := by
    rcases RootedGraph.ade_shapes shape.shape (by omega) with
      ⟨r,_⟩|⟨n,h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
    · omega
    · have e := shape.even n r (by simpa using h.card)
      rw [Nat.even_iff] at e
      have := h.card
      omega
    · have := h.card; omega
    · exact (shape.ne_seven r h.card).elim
    · have := h.card; omega
  obtain ⟨A,etale,size,unique⟩ := (extension_classification k _ other).mpr rank
  exact ⟨A,etale,(ade_rightModules hk A.X etale.1.2 etale.2).relabel
    (by omega) shape.shape size,unique⟩

end CatLib.SlTwo.SU2
