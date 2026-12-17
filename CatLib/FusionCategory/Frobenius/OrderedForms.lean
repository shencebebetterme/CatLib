/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:08:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedEdge

/-! # Functorial sections on ordered spheres

Use one system of sections on four-point spheres, independently of
the number of marked points and all colors. On higher spheres we only
use the standard chamber and the restriction of its own coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Disk.Cuts Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n r : ℕ} (V : Type) [AddCommGroup V] [Module ℂ V]

/-- The four-point section of [16, Thm. 4.27] in path coordinates.
The only change of variable required here exchanges zero and one. -/
structure FourForms (r : ℕ) where
  form : ∀ (ρ : Representation ℂ (Ordered r 4) V),
    ρ.IsSemisimpleRepresentation → Interval (Rep.of ρ)
  flat : ∀ ρ σ s t (L : Module.End ℂ V), (∀ g x, L (ρ g x) = σ g (L x)) →
    Preserves (form ρ s).toIntegral (form σ t).toIntegral id (MonoidHom.id _) L
  swap : ∀ ρ σ s t (L : Module.End ℂ V), (∀ g x, L (ρ (Four.turnPair r g) x) = σ g (L x)) →
    Preserves (form ρ s).toIntegral (form σ t).toIntegral Bool.not (Four.turnPair r) L

variable {V} (S : FourForms V r)

def FourForms.sections {G : Type} [Group G] (σ : Representation ℂ G V) :
    Sections (Rep.of σ) r where
  form f := S.form (σ.comp f)
  flat f k := S.flat (σ.comp f) (σ.comp k)
  swap f k := S.swap (σ.comp f) (σ.comp k)

/-- Pullbacks to a four-point curve with marking gerbes. The comparison
is only between the original system and its restriction. In particular,
there is no assumption on intertwiners from a colored braid group. -/
def OnEdge (ρ : Representation ℂ (Ordered r n) V)
    (p : Packets n) (ω : Integral (Rep.of ρ) Flag) {s x y : Diagonal} (e : Edge s x y) : Prop :=
  ∃ (h : Representation.IsSemisimpleRepresentation (ρ.comp (p.edge r e)))
    (F : Type) (_ : CommGroup F) (_ : Fintype F) (ι : F × Ordered r 4 →* Ordered r n),
    (∀ g, ι (1,g) = p.edge r e g) ∧
    Nonempty (Pullbacks ω (ends s x y) ι (S.form _ h).toIntegral)

def StandardChamber : Prop :=
  ∀ {m : ℕ}, 5 ≤ m → ∀ (ρ : Representation ℂ (Ordered r m) V),
    ρ.IsSemisimpleRepresentation → ∀ p : Packets m,
      ∃ ω : Integral (Rep.of ρ) Flag, ∀ {s x y} (e : Edge s x y), OnEdge S ρ p ω e

variable {S} {ρ : Representation ℂ (Ordered r n) V} {p : Packets n}
    {ω : Integral (Rep.of ρ) Flag} {s x y : Diagonal} {e : Edge s x y}

theorem OnEdge.restrict_value (h : OnEdge S ρ p ω e) :
    ∃ ss : Representation.IsSemisimpleRepresentation (ρ.comp (p.edge r e)),
    ∀ b : cocycles₁ (Rep.of ρ), ω.segment {s,x} {s,y} b =
      (S.form _ ss).value (restrict b (p.edge r e)) := by
  obtain ⟨ss,F,grp,fin,ι,he,⟨H⟩⟩ := h
  refine ⟨ss,fun b => H.compare b (restrict b (p.edge r e)) LinearMap.id ?_ 0 ?_ false true⟩
  · intro g x
    rw [he]
    rfl
  · intro g
    rw [he]
    change b _ - b _ = _
    rw [sub_self,map_zero,sub_self]

end CatLib.Frobenius.Hodge

namespace CatLib.Frobenius.External
open Hodge

/-- Ordered, color-independent instance of [15, §2] and [16, Thm. 4.27,
Rem. 5.4], with algebraic attachment and frame-forgetting in path
coordinates. -/
def OrderedFormsAt (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∃ S : FourForms V r, StandardChamber S

def OrderedForms : Prop := ∀ (r : ℕ), 0 < r → OrderedFormsAt r

end CatLib.Frobenius.External
