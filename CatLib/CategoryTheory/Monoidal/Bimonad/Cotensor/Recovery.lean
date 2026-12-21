/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:35:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.RightHopf

/-! # Recovering the defining central coalgebra from the adjunction -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable (M : Comodule H) (X : C)
local notation "T" => tensorComonad H

theorem left_induced :
    letI := S.monoidal
    letI := S.forgetOplax
    l (T).forget M = co M := S.leftInv_i M

theorem right_induced :
    letI := S.monoidal
    letI := S.forgetOplax
    Induced.r (T).forget M = S.r.rightCoaction M := S.rightInv_i M

theorem projection_left :
    letI := S.monoidal
    letI := S.forgetOplax
    u (T).adj X = 𝟙 (H ⊗ X) := by
  change ((S.leftInv (free H X)).f ≫ S.i (unit H) (free H X)) ≫ H ◁ (T).adj.counit.app X = _
  rw [S.leftInv_i,adj_e]
  exact (T).right_counit X

theorem projection_right :
    letI := S.monoidal
    letI := S.forgetOplax
    v (T).adj X = S.r.s X := by
  change ((S.rightInv (free H X)).f ≫ S.i (free H X) (unit H)) ≫ (T).adj.counit.app X ▷ H = _
  rw [S.rightInv_i,adj_e]
  change (co (free H X) ≫ S.r.s (H ⊗ X)) ≫ scalar H X ▷ H = _
  have c : co (free H X) ≫ H ◁ scalar H X = 𝟙 _ := (T).right_counit X
  rw [assoc,← S.r.natural,← assoc,c,id_comp]

/-- Theorem 6.4 under preservation of the defining equalizers by
tensoring on both sides. The counit is definitionally the original counit. -/
theorem hopf :
    letI := S.monoidal
    letI := S.forgetOplax
    letI := S.cofreeMonoidal
    (T).adj.IsMonoidal ∧
    (∀ M X, IsIso (Adjunction.left (T).adj M X)) ∧
    ((∀ X, IsIso (S.r.s X)) → ∀ X M, IsIso (Adjunction.right (T).adj X M)) ∧
    (l (T).forget (unit H) = Δ[H]) ∧
    ∀ X, u (T).adj X ≫ S.r.s X = v (T).adj X := by
  let := S.monoidal
  let := S.forgetOplax
  let := S.cofreeMonoidal
  refine ⟨S.adj_monoidal,S.left_hopf,?_,S.left_induced (unit H),?_⟩
  · intro h X M
    exact S.right_hopf M X
  · intro X
    rw [S.projection_left,S.projection_right]
    exact id_comp (S.r.s X)

end Cotensor
end CatLib.Bimonad
