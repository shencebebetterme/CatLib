/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:24:10 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Presentation
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.TensorCategory.Braided.Twist

/-! # Reversal and connected étale condensation in the Witt group

Both formulas are consequences of centralizer computations inside actual centers.
The convention for right modules is the positive one, hence the embeddings into
`Z(C_A)` have sources `Cʳᵉᵛ` and `C_A⁰`. See DMNO, Corollary 3.30 and Proposition 5.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
universe u

/-- The negative section of `Z(C)` consists precisely of the objects centralizing
every object of the positive section. This requires no finiteness assumption. -/
theorem FusionCenter.reverse_essImage_iff {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] (Z : Center C) :
    (reverseBraided (A := C)).essImage Z ↔ ∀ X, Centralizes ((Center.ofBraided C).obj X) Z := by
  constructor
  · rintro ⟨Y,⟨e⟩⟩ X
    exact ((centralizes_positive_iff (reverseBraided.obj Y) X).mpr rfl).symm.of_mono_right e.inv
  · intro h
    refine ⟨Z.1, ⟨eqToIso ?_⟩⟩
    symm
    rcases Z with ⟨V,b⟩
    apply congrArg (fun c : HalfBraiding V => (⟨V,c⟩ : Center C))
    have he (a d : HalfBraiding V) (w : ∀ T, (a.β T).hom = (d.β T).hom) : a = d := by
      cases a
      cases d
      congr
      funext T
      exact Iso.ext (w T)
    exact he _ _ fun X => (centralizes_positive_iff _ _).mp (h X).symm

/-- Keep the tensor category and replace the crossing by `c(Y,X)⁻¹`. -/
abbrev NondegenerateBraidedFusion.reverse {k : Type*} [Field k]
    (X : NondegenerateBraidedFusion k) : NondegenerateBraidedFusion k := by
  let nr := nondegenerate_reverse X.nd
  letI := reverseBraiding X.C
  exact @NondegenerateBraidedFusion.mk k _ X.C _ (BraidedFusionCategory.ofExisting k X.C) nr

namespace Witt
variable {k : Type u} [Field k] (X : Model k)

/-- Reverse a Witt generator, keeping it in the same universe. -/
abbrev Model.reverse : Model k := NondegenerateBraidedFusion.reverse X

variable [IsAlgClosed k] [CharZero k]

/-- The two sections `C → Z(C) ← Cʳᵉᵛ` exhibit a Deligne product. -/
def Model.centerProduct : Product X X.reverse (center k X.C) := by
  letI := FusionCategory.center k X.C
  letI := BraidedFusionCategory.ofExisting k (Center X.C)
  let F := Center.ofBraided X.C
  let G := reverseBraided (A := X.C)
  letI : F.Additive := ⟨by intros; apply Center.ext; rfl⟩
  letI : F.Linear k := ⟨by intros; apply Center.ext; rfl⟩
  letI : G.Additive := ⟨by intros; apply Center.ext; rfl⟩
  letI : G.Linear k := ⟨by intros; apply Center.ext; rfl⟩
  refine { F := F, G := G, ff := centerOfBraidedFullyFaithful, gg := ?_,
           centralizer := reverse_essImage_iff }
  exact @centerOfBraidedFullyFaithful X.C _ _ (reverseBraiding X.C)

/-- Braiding reversal implements additive inversion, `[Cʳᵉᵛ] = -[C]`. -/
@[simp] theorem reverse_class : classOf X.reverse = -classOf X :=
  eq_neg_of_add_eq_zero_right (X.centerProduct.add.trans (center_zero k X.C))

open CentralCondensation LocalModules
variable (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- The nondegenerate braided category of local right `A`-modules. -/
abbrev Model.condense : Model k := by
  letI := braidedFusion k A h
  exact ofCategory k (LocalModules A) (LocalModules.nondegenerate k A h X.nd)

/-- The two embeddings `Cʳᵉᵛ → Z(C_A) ← C_A⁰` exhibit a Deligne product. -/
def Model.condensationProduct :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    Product X.reverse (X.condense A h) (center k (RightModules A)) := by
  letI := h.1.1
  letI := RightModules.rigid k A h.1.2
  letI := RightModules.fusion k A h
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  letI := FusionCategory.center k (RightModules A)
  letI := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let F := induction A
  let G := centerEmbedding A
  letI : F.Additive := inductionAdditive k A
  letI : F.Linear k := inductionLinear k A
  letI : G.Additive := centerEmbeddingAdditive k A
  letI : G.Linear k := centerEmbeddingLinear k A
  exact { F := F, G := G, brF := inductionBraided A, brG := centerEmbeddingBraided A,
          ff := inductionFullyFaithful k A X.nd h.2, gg := centerEmbeddingFullyFaithful A,
          centralizer := local_essImage_iff A }

/-- Condensing a connected étale algebra preserves the Witt class, `[C] = [C_A⁰]`. -/
theorem condensation : classOf X = classOf (X.condense A h) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  have sum := (X.condensationProduct A h).add.trans (center_zero k (RightModules A))
  rw [reverse_class, neg_add_eq_zero] at sum
  exact sum

/-- A category consisting of sums of the tensor unit represents zero.
Indeed, its two identity embeddings are mutual centralizers. -/
theorem zero_of_units (t : ∀ V : X.C, IsSumOfTensorUnits V) : classOf X = 0 := by
  have p : Product X X X :=
    { F := 𝟭 X.C
      G := 𝟭 X.C
      ff := Functor.FullyFaithful.id _
      gg := Functor.FullyFaithful.id _
      centralizer := fun W => ⟨fun _ V => ((congrFun X.nd W).mpr (t W) V trivial).symm,
        fun _ => ⟨W, ⟨Iso.refl _⟩⟩⟩ }
  exact add_left_cancel (p.add.trans (add_zero _).symm)

/-- The existence of a Lagrangian algebra implies `[C] = 0`. -/
theorem zero_of_lagrangian (lag : IsLagrangianAlgebra k A) : classOf X = 0 := by
  rw [condensation X A lag.1]
  exact zero_of_units _ ((isLagrangianAlgebra_iff_local_units k A lag.1 X.nd).mp lag)

end Witt
end CatLib
