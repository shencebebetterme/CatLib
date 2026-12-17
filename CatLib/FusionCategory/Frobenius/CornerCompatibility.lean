/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:28:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChamberPrimitives
public import CatLib.FusionCategory.Frobenius.SeamPrimitive

/-! # Chamber compatibility at corners without joint fixed vectors

When the two diagonal twists at each corner have zero joint fixed
space, the endpoint primitives obtained by seam averaging are unique.
Hence all the edges agree at their shared corners. This works for any
four-point section, in every coefficient rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : FourForms V r) (ρ : Representation ℂ (Ordered r n) V) (p : Packets n)

/-- A nonzero vector fixed by both twists at some corner of the chart. -/
def FixedCorner : Prop :=
  ∃ s x, diagonal s ∧ diagonal x ∧ s ≠ x ∧ ¬ crosses s x ∧
    ∃ v : V, v ≠ 0 ∧ ρ (p.loopAt r s) v = v ∧ ρ (p.loopAt r x) v = v

theorem primitives_of_projection (hr : 0 < r) (ss : EdgeSemisimple ρ p)
    (b : cocycles₁ (Rep.of ρ)) (L : Module.End ℂ V)
    (lin : ∀ g v, L (ρ g v) = ρ g (L v)) (fixb : ∀ g, L (b g) = b g)
    (kill : ∀ s x, diagonal s → diagonal x → s ≠ x → ¬ crosses s x →
      ∀ v : V, ρ (p.loopAt r s) v = v → ρ (p.loopAt r x) v = v → L v = 0) :
    ∃ u, Primitives S ρ p ss b u := by
  let u (i : Flag) : V :=
    if h : ∃ v, Corner ρ p b i v then h.choose else 0
  have unique (s x) (hs : diagonal s) (hx : diagonal x) (ne : s ≠ x) (nc : ¬ crosses s x)
      (v) (hv : Corner ρ p b {s,x} v) : L (u {s,x}) = L v := by
    have hu : Corner ρ p b {s,x} (u {s,x}) := by
      rw [show u {s,x} = (show ∃ v, Corner ρ p b {s,x} v from ⟨v,hv⟩).choose from
        dite_eq_left ⟨v,hv⟩]
      exact Exists.choose_spec _
    have fix (d) (hd : d ∈ ({s,x} : Flag)) :
        ρ (p.loopAt r d) (u {s,x} - v) = u {s,x} - v := by
      rw [map_sub,eq_add_of_sub_eq (hu d hd),eq_add_of_sub_eq (hv d hd)]
      abel
    rw [← sub_eq_zero,← map_sub]
    exact kill s x hs hx ne nc _ (fix s (by simp)) (fix x (by simp))
  refine ⟨fun i => L (u i),?_⟩
  intro s x y e
  obtain ⟨v,w,hv,hw,h⟩ := S.edge_pair (ρ := ρ) (p := p) hr e (ss e) b
  dsimp only
  have sx : s ≠ x := fun eq => e.right (eq.symm ▸ e.alternate)
  have sy : s ≠ y := fun eq => e.left (eq.symm ▸ (show crosses y x from Or.symm e.alternate))
  rw [unique s x e.seam e.start sx e.left v hv,unique s y e.seam e.finish sy e.right w hw]
  refine ⟨?_,?_,?_⟩
  · rw [← lin,← map_sub,hv x (by simp),fixb]
  · rw [← lin,← map_sub,hw y (by simp),fixb]
  rw [← map_sub,h]
  exact S.flat _ _ (ss e) (ss e) L (fun t => lin (p.edge r e t))
    (restrict b (p.edge r e)) (restrict b (p.edge r e)) ⟨0,fun t => by
      change L (b (p.edge r e t)) - b (p.edge r e t) = _
      rw [fixb,sub_self,map_zero,sub_self]⟩ false true 1

theorem primitives_of_no_fixed_corner (hr : 0 < r) (ss : EdgeSemisimple ρ p)
    (none : ¬ FixedCorner ρ p) (b : cocycles₁ (Rep.of ρ)) :
    ∃ u, Primitives S ρ p ss b u := by
  apply primitives_of_projection S ρ p hr ss b LinearMap.id (fun _ _ => rfl) (fun _ => rfl)
  intro s x hs hx distinct nc v a d
  by_contra ne
  exact none ⟨s,x,hs,hx,distinct,nc,v,ne,a,d⟩

theorem compatible_of_no_fixed_corner (hr : 0 < r) (ss : EdgeSemisimple ρ p)
    (none : ¬ FixedCorner ρ p) : Compatible S ρ p :=
  compatible_of_primitives S ρ p ss (primitives_of_no_fixed_corner S ρ p hr ss none)

/-- The only cocycles requiring a comparison are those without a
common primitive on the chart and with a fixed vector at some corner. -/
def ChamberEquations : Prop :=
  ∀ {m : ℕ}, 5 ≤ m → ∀ (σ : Representation ℂ (Ordered r m) V),
    σ.IsSemisimpleRepresentation → ∀ a : Packets m,
      ∃ ss : EdgeSemisimple σ a, FixedCorner σ a →
        ∀ b : cocycles₁ (Rep.of σ),
          (¬ ∃ v : V, ∀ x, diagonal x → σ (a.loopAt r x) v - v = b (a.loopAt r x)) →
          ∃ u, Primitives S σ a ss b u

theorem standardChamber_iff_equations (hr : 0 < r) :
    StandardChamber S ↔ ChamberEquations S := by
  constructor
  · intro h m hm σ semi a
    obtain ⟨ss,solve⟩ := (compatible_iff S σ a).mp (h hm σ semi a)
    exact ⟨ss,fun _ b _ => solve b⟩
  intro h m hm σ semi a
  obtain ⟨ss,solve⟩ := h hm σ semi a
  apply compatible_of_primitives S σ a ss
  intro b
  by_cases fix : FixedCorner σ a
  · by_cases c : ∃ v : V, ∀ x, diagonal x → σ (a.loopAt r x) v - v = b (a.loopAt r x)
    · obtain ⟨v,hv⟩ := c
      exact primitives_of_common S σ a ss b v hv
    exact solve fix b c
  exact primitives_of_no_fixed_corner S σ a hr ss fix b

end CatLib.Frobenius.Hodge

namespace CatLib.Frobenius.External
open Hodge

def ChamberEquationsAt (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∃ S : FourForms V r, ChamberEquations S

theorem orderedFormsAt_iff_equations {r : ℕ} (hr : 0 < r) :
    OrderedFormsAt r ↔ ChamberEquationsAt r := by
  unfold OrderedFormsAt ChamberEquationsAt
  simp only [standardChamber_iff_equations _ hr]

end CatLib.Frobenius.External
