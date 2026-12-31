/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:25:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IterateFullFaces

/-! # A nonzero class on all translates of a bad system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

local notation "Γ" => GroupOf r n
local notation "ι" => External.Companion.incl (Ordered r n)

open Boundary groupCohomology

def Undetected (τ : Representation ℂ (Ordered r n) V) : Prop :=
  ∃ b : cocycles₁ (Rep.of τ), OnFaces b ∧ H1π _ b ≠ 0

theorem Undetected.no_fan (h : Undetected τ) (hn : 5 ≤ n) : ¬ FanDetection τ := by
  obtain ⟨b,l,e⟩ := h
  exact fun k => e (k b (l.fan hn))

theorem Carries.transfer [FiniteDimensional ℂ V] {α : GroupOf r n →* GroupOf r n}
    (h : Carries α) (j : Continuous α) (q : Surjective α)
    (c : PlaceContinuous κ.toRingHom ρ) (b : Undetected (discrete ρ)) :
    Undetected (discrete (ρ.comp α)) := by
  have := ordered_fg r n
  obtain ⟨d,s,nz⟩ := b
  obtain ⟨B,l,e⟩ := extend_cocycle c d
  have i : restrict B ι = d := Subtype.ext (funext e)
  refine ⟨restrict B (α.comp ι),h.pull c l (i.symm ▸ s),?_⟩
  intro zero
  obtain ⟨v,m⟩ := (H1π_eq_zero_iff _).mp zero
  have k : ∀ x, ρ (α x) v - v = B (α x) :=
    (((c.map (LinearMap.applyₗ v)).sub (.const v)).comp j).dense_ext (l.comp j)
      (incl_dense _) (fun g => congrFun m g)
  apply nz
  refine (H1π_eq_zero_iff _).mpr ⟨v,funext fun g => ?_⟩
  change ρ (ι g) v - v = d g
  rw [← e]
  obtain ⟨x,u⟩ := q (ι g)
  rw [← u,k]

variable [FiniteDimensional ℂ V]

theorem Testing.translate_failure (t : Testing κ p r n D f σ) (m : NaturalReorders σ)
    (c : PlaceContinuous κ.toRingHom ρ) (b : Undetected (discrete ρ)) (k : ℕ) :
    Undetected (translate σ ρ k) := by
  have e : (Pencil.power σ.toMonoidHom k : Γ → Γ) = σ^[k] :=
    funext (Pencil.power_iterate _ _)
  exact (t.carries m k).transfer (by rw [e]; exact σ.continuous.iterate _)
    (by rw [e]; exact t.onto.iterate _) c b

/-- All translates have exactly the same image algebra. The
restriction condition on *all* reordered faces persists. -/
theorem Testing.variations (t : Testing κ p r n D f σ) (m : NaturalReorders σ)
    (size : 5 ≤ n) (c : PlaceContinuous κ.toRingHom ρ)
    (s : (discrete ρ).IsSemisimpleRepresentation) (b : Undetected (discrete ρ)) (k : ℕ) :
    SameData (discrete ρ) (translate σ ρ k) ∧ Undetected (translate σ ρ k) := by
  have d := t.translate_failure m c b k
  refine ⟨⟨d.no_fan size,?_,fun i => translate_simple t c i k,translate_span t c k,?_⟩,d⟩
  · exact (RepresentationTheory.semisimple_iff_of_span_eq _ _ (translate_span t c k)).mpr s
  intro u v uv vn
  obtain ⟨x,e⟩ := t.meridian_conjugate uv vn k
  refine ⟨ρ x,(Group.isUnit x).map ρ,?_⟩
  rw [translate_apply,← map_mul,e,map_mul]
  rfl

end Association

end CatLib.Frobenius.Growth
