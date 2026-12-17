/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:52:21 +08:00
-/
import CatLib.CategoryTheory.Monoidal.AssociatorGaugeTorsor

/-! EGNO 2.6.1(i)–(ii) at a fixed group homomorphism. -/

open CatLib CatLib.AssociatorGauge groupCohomology

universe u
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]
  (ω : G → G → G → A) (θ : H → H → H → A) (f : G →* H)

local notation "η" => (fun a b c => θ (f a) (f b) (f c))

example (hω : IsAssociatorCocycle ω) (hθ : IsAssociatorCocycle θ) :
    Nonempty (Gauge ω η) ↔ hω.cohomologyClass = (hθ.comap f).cohomologyClass :=
  nonempty_gauge_iff hω (hθ.comap f)

example (j l : Gauge ω η) :
    classOf j = classOf l ↔
      ∃ s : G → A, ∀ a b, j.val a b * s (a*b) = l.val a b * (s b * s a) := by
  rw [classOf_eq_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.val,s.property⟩, fun ⟨s,h⟩ => ⟨⟨s,h⟩⟩⟩

noncomputable example (j l : Gauge ω η) [Nonempty (Iso j.val l.val)] :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G A) 1)
      {s : G → A // ∀ a b, j.val a b * s (a*b) = l.val a b * (s b * s a)} :=
  isoTorsor j.val l.val

example (j l : Gauge ω η) [Nonempty (Iso j.val l.val)] (s t : Iso j.val l.val) :
    letI := isoTorsor j.val l.val
    ∃! ξ : H1 (trivialAssociatorCoefficients G A), ξ +ᵥ s = t := by
  let := isoTorsor j.val l.val
  exact ⟨t -ᵥ s, vsub_vadd t s, fun ξ eq => by rw [← eq, vadd_vsub]⟩

noncomputable example [Nonempty (Gauge ω η)] :
    AddTorsor (groupCohomology (trivialAssociatorCoefficients G A) 2) (Classes ω η) :=
  classesTorsor ω η

example [Nonempty (Gauge ω η)] (x y : Classes ω η) :
    letI := classesTorsor ω η
    ∃! ξ : H2 (trivialAssociatorCoefficients G A), ξ +ᵥ x = y := by
  let := classesTorsor ω η
  exact ⟨y -ᵥ x, vsub_vadd y x, fun ξ eq => by rw [← eq, vadd_vsub]⟩

#print axioms CatLib.AssociatorGauge.h1Equiv
#print axioms CatLib.AssociatorGauge.isoTorsor
#print axioms CatLib.AssociatorGauge.iso_vadd_apply
#print axioms CatLib.AssociatorGauge.nonempty_gauge_iff
#print axioms CatLib.AssociatorGauge.classOf_eq_iff
#print axioms CatLib.AssociatorGauge.Gauge.classification
#print axioms CatLib.AssociatorGauge.classesTorsor
#print axioms CatLib.AssociatorGauge.classes_vsub
#print axioms CatLib.AssociatorGauge.classes_vadd
