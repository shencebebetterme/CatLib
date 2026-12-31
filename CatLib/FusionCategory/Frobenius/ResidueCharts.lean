/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:06:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PolynomialCharts

/-! # Polynomial and tame coordinates on the residue charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {J E R k K : Type} [CommRing R] [Field k] [Field K] [Algebra k K]
    {n m : ℕ} {a y : E → Kˣ} {i : Choice E}

theorem affine_eq (k : Type) [Field k] [Algebra k K] (w : J → Kˣ) (j : J) :
    (affine k (values w) j).toSubring = baseRing (algebraMap k K) w j := by
  have eq (l : J) : values w l / values w j = ((w j)⁻¹).val * (w l).val := by
    rw [values,values,div_eq_mul_inv,mul_comm,Units.val_inv_eq_inv_val]
  apply le_antisymm
  · intro x hx
    change x ∈ Algebra.adjoin k (range fun l => values w l / values w j) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      change values w l / values w j ∈ _
      rw [eq]
      exact base_ratio _ _ _ _
    | algebraMap c => exact base_scalar _ _ _ _
    | add _ _ _ _ u v => exact Subring.add_mem _ u v
    | mul _ _ _ _ u v => exact Subring.mul_mem _ u v
  apply base_le (affine k (values w) j).algebraMap_mem
  intro l
  rw [← eq]
  exact ratio _ _ _ _

def reduce (r : R →+* K) (v : E → Rˣ) : E → Kˣ := fun d => Units.map r.toMonoidHom (v d)

variable [Fintype E]

theorem weight_reduce (r : R →+* K) (v : E → Rˣ) :
    weights r (weight v) = values (weight (reduce r v)) := by
  funext j
  change (Units.map r.toMonoidHom (weight v j)).val = _
  rw [weight,map_inv,map_prod]
  rfl

omit [Fintype E] in
theorem axes_reduce {z : E → K} (g : ∀ j, Flag k z j n) (v : E → Rˣ) (r : R →+* K) :
    r ∘ values (axes g v i) = values ((g i).coord (reduce r v)) := by
  funext t
  change (Units.map r.toMonoidHom (_ / _)).val = _
  rw [map_div]
  rfl

namespace Flag

variable (g : Flag k (values a) i n)

/-- The base after adjoining roots of the adjacent ratios. -/
def rooted (y : E → Kˣ) : Subring K :=
  (affine k (values (weight a)) i).toSubring ⊔ poly (algebraMap k K) (values (g.coord y))

theorem ordinary_principal :
    ∃ d, Principal (poly (algebraMap k K) (values (g.coord a)))
      (affine k (values (weight a)) i).toSubring d := by
  rw [affine_eq]
  exact principal_chart g (residue_compatible k a)

theorem root_principal (root : ∀ d, y d ^ m = a d) :
    ∃ d, Principal (poly (algebraMap k K) (values (g.coord y))) (g.rooted y) d := by
  obtain ⟨d,h⟩ := g.ordinary_principal
  refine ⟨d,h.of_larger ?_ le_sup_right le_sup_left (fun _ u v => sup_le v u)⟩
  apply poly_le (poly_scalar _ _)
  intro j
  rw [values,coord,← ratio_power root]
  exact Subring.pow_mem _ (poly_coord _ _ j) _

variable [Algebra.IsAlgebraic (IntermediateField.adjoin k (range (values a))) K]
    (one : ∃ d, a d = 1) {v : Fin n → K} (ind : AlgebraicIndependent k v)

include one ind

theorem ordinary_parameters : ∃ b,
    Parameters (algebraMap k K) (values (g.coord a))
      (affine k (values (weight a)) i).toSubring b :=
  Parameters.exists_of_principal
    (g.independent one (m := 1) (fun _ => pow_one _) ind) g.ordinary_principal

theorem root_parameters (root : ∀ d, y d ^ m = a d) :
    ∃ b, Parameters (algebraMap k K) (values (g.coord y)) (g.rooted y) b :=
  Parameters.exists_of_principal (g.independent one root ind) (g.root_principal root)

end Flag

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
