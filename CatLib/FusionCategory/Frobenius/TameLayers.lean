/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:16:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameChartPoints

/-! # Finite layers of a cover of an arrangement complement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    {a y : E → Kˣ} {L : IntermediateField k K}

abbrev fieldOf (k : Type) [Field k] [Algebra k K] (a : E → Kˣ) :=
  adjoin k (range (values a))

/-- A finite layer containing roots of the arrangement forms. Inertia
is tested on the normalization only after fixing the adjacent roots. -/
structure Layer (m : ℕ) (a y : E → Kˣ) (L : IntermediateField k K)
    (f : ∀ i, Flag k (values a) i n) : Prop where
  pos : 0 < m
  one : ∃ d, a d = 1
  ind : ∃ v : Fin n → K, AlgebraicIndependent k v
  root : ∀ d, y d ^ m = a d
  mem : ∀ d, (y d).val ∈ L
  free : ∀ i, NoInertia (fieldOf k (axes f y i)) L (ring k (weight a) i)

namespace Layer

variable {f : ∀ i, Flag k (values a) i n} (A : Layer m a y L f)

include A

theorem contains : fieldOf k a ≤ L := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨d,rfl⟩
  rw [values,← A.root,Units.val_pow_eq_pow_val]
  exact pow_mem (A.mem _) _

theorem axes_in (i) : fieldOf k (axes f y i) ≤ L := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨j,rfl⟩
  rw [values,axes,Flag.coord,Units.val_div_eq_div_val]
  exact L.div_mem (A.mem _) (A.mem _)

theorem axes_above (i) : fieldOf k a ≤ fieldOf k (axes f y i) :=
  (f i).field A.one A.root

theorem unroot (i) (b c : E)
    (h : (a b / a c).val ∈ charts (weight a) L i) :
    (y b / y c).val ∈ charts (weight a) L i := by
  apply norm_root A.pos
  · rw [Units.val_div_eq_div_val]
    exact L.div_mem (A.mem _) (A.mem _)
  rw [ratio_power A.root]
  exact h

variable [Algebra.IsAlgebraic (fieldOf k a) K]

theorem normal (i) : Normal (ring k (weight a) i) (fieldOf k a) := by
  obtain ⟨_,ind⟩ := A.ind
  exact (f i).ordinary_normal A.one ind

theorem sub (i) : ring k (weight a) i ≤ L.toSubring :=
  (A.normal i).le.trans (show (fieldOf k a).toSubring ≤ _ from A.contains)

theorem base (i) : ring k (weight a) i ≤ charts (weight a) L i := norm_base (A.sub i)

theorem ratios (i) : regular a i (charts (weight a) L i) := by
  intro s d hd
  apply A.base
  rw [ring,affine_eq]
  exact chart a _ i _ _ hd

variable [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]

theorem cover : Cover k (values (weight a)) (charts (weight a) L) (overlap (weight a) L) :=
  Arrangement.cover _ _ _ A.normal A.contains

omit [FiniteDimensional (fieldOf k a) L] in
theorem stable (i) : Stable (action (fieldOf k a)) (charts (weight a) L i) :=
  chart_stable (A.normal i).le

theorem finite (i) : Finite (A.stable i).action.range :=
  chart_finite _

variable [IsAlgClosed K]

theorem fixed (x : K) (h : x ∈ invariants (action (fieldOf k a))) (i)
    (u : x ∈ charts (weight a) L i) : x ∈ affine k (values (weight a)) i :=
  (A.normal i).descends (layer_fixed u.1 h) u.2

variable [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p]

theorem coordinates (i) :
    Coordinates p (values (axes f y i)) (charts (weight a) L i) := by
  obtain ⟨_,ind⟩ := A.ind
  obtain ⟨b,h⟩ := (f i).root_parameters A.one ind A.root
  have eq := (f i).norm_eq_root (L := L) A.pos A.root
  rw [charts,ring,eq]
  exact ((A.free i).congr eq).coordinates h (A.axes_above i) (A.axes_in i)

theorem cross (i j) :
    Coordinates p (values (axes f y i)) (overlap (weight a) L i j) := by
  have h := overlap_principal k (weight a) L A.sub i j
  apply localize h (A.coordinates i)
  apply clear_independent (A.coordinates i).ind
  intro x m
  obtain ⟨r,t⟩ := h.clear x m
  exact ⟨_,Subring.pow_mem _ h.mem r,pow_ne_zero r (Units.ne_zero _),by rw [mul_comm]; exact t⟩

end Layer

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
