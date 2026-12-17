/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:21:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProductLimits
public import CatLib.CategoryTheory.Abelian.Finite

/-! # Products of linear abelian categories

The product category has componentwise exact sequences. The instances are
scoped so that the same product type can also carry other constructions.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianProduct

open CategoryTheory Limits CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]

section
variable [Preadditive C] [Preadditive D]

scoped instance preadditive : Preadditive (C × D) where
  homGroup P Q := inferInstanceAs (AddCommGroup ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
  add_comp _ _ _ f g h := Prod.hom_ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
    (Preadditive.add_comp _ _ _ f.2 g.2 h.2)
  comp_add _ _ _ f g h := Prod.hom_ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 h.2)

scoped instance linear (k : Type*) [Semiring k] [Linear k C] [Linear k D] :
    Linear k (C × D) where
  homModule P Q := inferInstanceAs (Module k ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
  smul_comp _ _ _ r f g := Prod.hom_ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.hom_ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

variable {X Y Z : C × D}

omit [Preadditive C] [Preadditive D] in
theorem mono_iff (f : X ⟶ Y) : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro hf
    constructor
    · refine ⟨fun {W} u v huv => ?_⟩
      exact congrArg _root_.Prod.fst ((cancel_mono f).mp (show
        (⟨u, 𝟙 X.2⟩ : (W, X.2) ⟶ X) ≫ f =
          (⟨v, 𝟙 X.2⟩ : (W, X.2) ⟶ X) ≫ f from Prod.hom_ext huv rfl))
    · refine ⟨fun {W} u v huv => ?_⟩
      exact congrArg _root_.Prod.snd ((cancel_mono f).mp (show
        (⟨𝟙 X.1, u⟩ : (X.1, W) ⟶ X) ≫ f =
          (⟨𝟙 X.1, v⟩ : (X.1, W) ⟶ X) ≫ f from Prod.hom_ext rfl huv))
  · rintro ⟨a, b⟩
    exact ⟨fun _ _ h => Prod.hom_ext ((cancel_mono f.1).mp (congrArg _root_.Prod.fst h))
      ((cancel_mono f.2).mp (congrArg _root_.Prod.snd h))⟩

omit [Preadditive C] [Preadditive D] in
theorem epi_iff (f : X ⟶ Y) : Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  constructor
  · intro hf
    constructor
    · refine ⟨fun {W} u v huv => ?_⟩
      exact congrArg _root_.Prod.fst ((cancel_epi f).mp (show
        f ≫ (⟨u, 𝟙 Y.2⟩ : Y ⟶ (W, Y.2)) =
          f ≫ (⟨v, 𝟙 Y.2⟩ : Y ⟶ (W, Y.2)) from Prod.hom_ext huv rfl))
    · refine ⟨fun {W} u v huv => ?_⟩
      exact congrArg _root_.Prod.snd ((cancel_epi f).mp (show
        f ≫ (⟨𝟙 Y.1, u⟩ : Y ⟶ (Y.1, W)) =
          f ≫ (⟨𝟙 Y.1, v⟩ : Y ⟶ (Y.1, W)) from Prod.hom_ext rfl huv))
  · rintro ⟨a, b⟩
    exact ⟨fun _ _ h => Prod.hom_ext ((cancel_epi f.1).mp (congrArg _root_.Prod.fst h))
      ((cancel_epi f.2).mp (congrArg _root_.Prod.snd h))⟩

variable {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0)

/-- A pair of kernels represents the kernel in the product. -/
def isLimitKernel [Mono f]
    (a : IsLimit (KernelFork.ofι f.1 (show f.1 ≫ g.1 = 0 from congrArg _root_.Prod.fst w)))
    (b : IsLimit (KernelFork.ofι f.2 (show f.2 ≫ g.2 = 0 from congrArg _root_.Prod.snd w))) :
    IsLimit (KernelFork.ofι f w) :=
  KernelFork.IsLimit.ofι' f w fun u hu =>
    let l := KernelFork.IsLimit.lift' a u.1 (congrArg _root_.Prod.fst hu)
    let r := KernelFork.IsLimit.lift' b u.2 (congrArg _root_.Prod.snd hu)
    ⟨⟨l.val, r.val⟩, Prod.hom_ext l.property r.property⟩

/-- A pair of cokernels represents the cokernel in the product. -/
def isColimitCokernel [Epi g]
    (a : IsColimit (CokernelCofork.ofπ g.1 (show f.1 ≫ g.1 = 0 from congrArg _root_.Prod.fst w)))
    (b : IsColimit (CokernelCofork.ofπ g.2 (show f.2 ≫ g.2 = 0 from congrArg _root_.Prod.snd w))) :
    IsColimit (CokernelCofork.ofπ g w) :=
  CokernelCofork.IsColimit.ofπ' g w fun u hu =>
    let l := CokernelCofork.IsColimit.desc' a u.1 (congrArg _root_.Prod.fst hu)
    let r := CokernelCofork.IsColimit.desc' b u.2 (congrArg _root_.Prod.snd hu)
    ⟨⟨l.val, r.val⟩, Prod.hom_ext l.property r.property⟩
end

variable [Abelian C] [Abelian D]

/-- The product abelian structure, using the usual product of Hom groups. -/
scoped instance abelian : Abelian (C × D) := by
  letI : HasFiniteLimits (C × D) := ⟨fun _ _ _ => inferInstance⟩
  letI : HasFiniteColimits (C × D) := ⟨fun _ _ _ => inferInstance⟩
  exact {
    normalMonoOfMono := fun {X Y} f hf => by
      obtain ⟨a, b⟩ := (mono_iff f).mp hf
      let l := normalMonoOfMono f.1
      let r := normalMonoOfMono f.2
      let g : Y ⟶ (l.Z, r.Z) := ⟨l.g, r.g⟩
      have w : f ≫ g = 0 := Prod.hom_ext l.w r.w
      exact ⟨⟨_, g, w, isLimitKernel w l.isLimit r.isLimit⟩⟩
    normalEpiOfEpi := fun {X Y} f hf => by
      obtain ⟨a, b⟩ := (epi_iff f).mp hf
      let l := normalEpiOfEpi f.1
      let r := normalEpiOfEpi f.2
      let g : (l.W, r.W) ⟶ X := ⟨l.g, r.g⟩
      have w : g ≫ f = 0 := Prod.hom_ext l.w r.w
      exact ⟨⟨_, g, w, isColimitCokernel w l.isColimit r.isColimit⟩⟩ }

end CatLib.AbelianProduct
