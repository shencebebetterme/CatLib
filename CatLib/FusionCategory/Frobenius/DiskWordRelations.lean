/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:52:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskWordFaces

/-! # Testing both chamber identities on the original tensor words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]

namespace Spelling

variable (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _) (c : I → ℕ)

/-- Raw evaluations on invariants of four words. -/
abbrev Values :=
  ∀ ⦃a b d e : Index I⦄ (u : Spelling a) (v : Spelling b) (w : Spelling d) (x : Spelling e),
    (𝟙_ C ⟶ four F u v w x) → ℂ

def raw (ξ : FieldFour F) : Values F :=
  fun _ _ _ _ u v w x => pullback F u v w x ξ

def CyclicOnWords (R : Values F) : Prop :=
  ∀ ⦃a b d e : Index I⦄ (u : Spelling a) (v : Spelling b) (w : Spelling d) (x : Spelling e),
    Active c a b d e → ∀ z, R u v w x z + R x u v w (z ≫ cycle F u v w x) = 0

def PentagonOnWords (R : Values F) : Prop :=
  ∀ ⦃a b d e s : Index I⦄ (u : Spelling a) (v : Spelling b) (w : Spelling d)
    (x : Spelling e) (y : Spelling s),
    0 < a.1 → 0 < b.1 → 0 < d.1 → 0 < e.1 → 0 < s.1 →
    c = a.2.val + b.2.val + d.2.val + e.2.val + s.2.val →
    ∀ z : 𝟙_ C ⟶ five F u v w x y,
    R (join u v) w x y (z ≫ face0 F u v w x y) -
    R u (join v w) x y (z ≫ face1 F u v w x y) +
    R u v (join w x) y (z ≫ face2 F u v w x y) -
    R u v w (join x y) (z ≫ face3 F u v w x y) +
    R (join y u) v w x (z ≫ face4 F u v w x y) = 0

include ht in
theorem cyclic_iff (ξ : FieldFour F) :
    PositiveCyclic F c t.toPivotal ξ ↔ CyclicOnWords F c (raw F ξ) := by
  constructor
  · intro h a b d e u v w x ha z
    simpa only [raw,pullback,cycle_shift F u v w x t ht] using
      h a b d e ha (z ≫ q4 F u v w x)
  · intro h a b d e ha z
    let q := q4 F (chosen a) (chosen b) (chosen d) (chosen e)
    let := FusionCategory.projective ℂ (𝟙_ C)
    obtain ⟨z',rfl⟩ : ∃ z', z' ≫ q = z :=
      ⟨Projective.factorThru z q,Projective.factorThru_comp _ _⟩
    simpa only [raw,pullback,q,cycle_shift F _ _ _ _ t ht] using
      h (chosen a) (chosen b) (chosen d) (chosen e) ha z'

include ht in
theorem pentagon_iff (ξ : FieldFour F) :
    PositivePentagon F t.toPivotal c ξ ↔ PentagonOnWords F c (raw F ξ) := by
  constructor
  · intro h a b d e s u v w x y ha hb hd he hs hc z
    simpa only [raw,pullback,edge4_desc F u v w x y t ht,Category.assoc,edge0_desc,
      edge1_desc,edge2_desc,edge3_desc] using
      h a b d e s ha hb hd he hs hc (z ≫ q5 F u v w x y)
  · intro h a b d e s ha hb hd he hs hc z
    let q := q5 F (chosen a) (chosen b) (chosen d) (chosen e) (chosen s)
    let := FusionCategory.projective ℂ (𝟙_ C)
    obtain ⟨z',rfl⟩ : ∃ z', z' ≫ q = z :=
      ⟨Projective.factorThru z q,Projective.factorThru_comp _ _⟩
    simpa only [raw,pullback,q,edge4_desc F _ _ _ _ _ t ht,Category.assoc,edge0_desc,
      edge1_desc,edge2_desc,edge3_desc] using
      h (chosen a) (chosen b) (chosen d) (chosen e) (chosen s) ha hb hd he hs hc z'

end Spelling
end CatLib.Frobenius.Disk
