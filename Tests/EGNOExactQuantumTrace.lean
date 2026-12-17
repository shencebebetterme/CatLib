/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:03:18 +08:00
-/
import CatLib.TensorCategory.ExactQuantumTrace

/-! # EGNO 4.7.5 without semisimplicity, a field, or a simple unit -/

open CategoryTheory CatLib

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] (S : ShortComplex C) (h : S.ShortExact)
include h

example (a : S.X₁ ⟶ (doubleDual C).obj S.X₁) (b : S.X₂ ⟶ (doubleDual C).obj S.X₂)
    (hf : S.f ≫ b = a ≫ (doubleDual C).map S.f) :
    ∃! c : S.X₃ ⟶ (doubleDual C).obj S.X₃, S.g ≫ c = b ≫ (doubleDual C).map S.g ∧
      leftQuantumTrace b = leftQuantumTrace a + leftQuantumTrace c :=
  leftQuantumTrace_of_stable S h a b hf

example (a : S.X₁ ⟶ (ᘁ(ᘁS.X₁) : C)) (b : S.X₂ ⟶ (ᘁ(ᘁS.X₂) : C))
    (hf : S.f ≫ b = a ≫ ᘁ(ᘁS.f)) :
    ∃! c : S.X₃ ⟶ (ᘁ(ᘁS.X₃) : C), (S.g ≫ c = b ≫ ᘁ(ᘁS.g)) ∧
      rightQuantumTrace b = rightQuantumTrace a + rightQuantumTrace c :=
  rightQuantumTrace_of_stable S h a b hf

example (p : PivotalStructure C) : p.dim S.X₂ = p.dim S.X₁ + p.dim S.X₃ :=
  p.dim_shortExact S h

#print axioms leftQuantumTrace_shortExact
#print axioms rightQuantumTrace_shortExact
#print axioms leftQuantumTrace_of_stable
#print axioms rightQuantumTrace_of_stable
#print axioms PivotalStructure.dim_shortExact
