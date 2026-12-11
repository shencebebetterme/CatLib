import CatLib.CategoryTheory.Abelian.SocleStep

/-! Structural steps in the proof of EGNO 4.12.6. -/

open CategoryTheory CategoryTheory.Limits CatLib

variable {C : Type*} [Category* C] [Abelian C] {A X : C}

example {S : Subobject X} (h : IsSocle S) (hA : IsFiniteSemisimple A) (f : A ⟶ X) :
    ∃ g : A ⟶ (S : C), g ≫ S.arrow = f :=
  h.factors hA f

example (S : Subobject X) (W : Subobject (cokernel S.arrow)) :
    let P := (Subobject.pullback (cokernel.π S.arrow)).obj W
    ∃ (i : (S : C) ⟶ (P : C)) (p : (P : C) ⟶ (W : C)),
      Mono i ∧ Epi p ∧ i ≫ p = 0 ∧ i ≫ P.arrow = S.arrow ∧
      p ≫ W.arrow = P.arrow ≫ cokernel.π S.arrow := by
  obtain ⟨i, p, z, hi, hp, ex⟩ := shortExact_pullback_cokernel S W
  exact ⟨i, p, ex.mono_f, ex.epi_g, z, hi, hp⟩

#print axioms CatLib.IsSocle.factors
#print axioms CatLib.shortExact_pullback_cokernel
