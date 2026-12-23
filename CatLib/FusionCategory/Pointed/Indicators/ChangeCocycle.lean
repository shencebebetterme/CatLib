/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:46:55 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.SubgroupTransport

/-! # Changing the cocycle off the subgroup

When two associators agree whenever any argument belongs to H, the same
left and right actions define the same abelian category of subgroup bimodules.
The balanced tensor associator need not be preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory GradedVec GradedVec.SubgroupAlgebra TwistedGradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 95000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] {ω v : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {l : IsAssociatorCocycle v}

/-- Only the three slices meeting the subgroup can affect bimodule actions. -/
def Agree (H : Subgroup G) (ω v : G → G → G → kˣ) : Prop :=
  ∀ a b c, a ∈ H ∨ b ∈ H ∨ c ∈ H → ω a b c = v a b c

namespace Agree

variable {H : Subgroup G} (e : Agree H ω v)

theorem symm (e : Agree H ω v) : Agree H v ω := fun a b c z => (e a b c z).symm

include e in
theorem law {ψ : H → H → kˣ} (p : IsSubgroupAlgebraCochain ω H ψ) :
    IsSubgroupAlgebraCochain v H ψ := by
  intro a b c
  rw [← e a b c (.inl a.property)]
  exact p a b c

variable (P : SubgroupDatum h) (l : IsAssociatorCocycle v) (d : Agree P.H ω v)

def datum (d : Agree P.H ω v) : SubgroupDatum l := ⟨P.H,P.ψ,d.law P.law⟩

variable [Finite G]
local notation "B" => SubgroupDatum.alg (datum P l d)
local notation "V" => P.alg.X.obj

omit [Finite G] in
include e in
private theorem assoc (X Y Z : Discrete G ⥤ ModuleCat k)
    (supp : ∀ a b c, a ∈ H ∨ b ∈ H ∨ c ∈ H ∨
      (∀ x : X.obj ⟨a⟩, x = 0) ∨ (∀ y : Y.obj ⟨b⟩, y = 0) ∨ (∀ z : Z.obj ⟨c⟩, z = 0)) :
    twistAssociator ω X Y Z = twistAssociator v X Y Z := by
  apply Iso.ext
  apply leftTriple_ext
  intro a b c x y z
  by_cases h : a ∈ H ∨ b ∈ H ∨ c ∈ H
  · simp only [twistAssociator_hom_pureTensor, e a b c h]
  push Not at h
  rcases (supp a b c).resolve_left h.1 |>.resolve_left h.2.1 |>.resolve_left h.2.2 with p|p|p
  · simp [p x]
  · simp [p y]
  · simp [p z]

/-- Keep the carrier and both actions. -/
def change (M : Bimod P.alg P.alg) : Bimod (B) (B) where
  X := M.X
  actLeft := M.actLeft
  actRight := M.actRight
  one_actLeft := by
    refine M.one_actLeft.trans ?_
    apply ObjectProperty.hom_ext (IsFinite k G)
    change (twistLeftUnitor ω M.X.obj).hom = (twistLeftUnitor v M.X.obj).hom
    simp only [twistLeftUnitor, d 1 1 _ (.inl P.H.one_mem)]
  actRight_one := by
    refine M.actRight_one.trans ?_
    apply ObjectProperty.hom_ext (IsFinite k G)
    change (twistRightUnitor ω M.X.obj).hom = (twistRightUnitor v M.X.obj).hom
    simp only [twistRightUnitor, d _ 1 1 (.inr (.inl P.H.one_mem))]
  left_assoc := by
    refine M.left_assoc.trans ?_
    apply congrArg (· ≫ _)
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact congrArg Iso.hom (d.assoc (V) (V) M.X.obj fun a _ _ =>
      if ha : a ∈ P.H then .inl ha else .inr (.inr (.inr (.inl (off_zero P.H (Set.toFinite _) ha)))))
  right_assoc := by
    refine M.right_assoc.trans ?_
    apply congrArg (· ≫ _)
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact congrArg Iso.inv (d.assoc M.X.obj (V) (V) fun _ b _ =>
      if hb : b ∈ P.H then .inr (.inl hb) else .inr (.inr (.inr (.inr (.inl (off_zero P.H (Set.toFinite _) hb))))))
  middle_assoc := by
    refine M.middle_assoc.trans ?_
    apply congrArg (· ≫ _)
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact congrArg Iso.hom (d.assoc (V) M.X.obj (V) fun a _ _ =>
      if ha : a ∈ P.H then .inl ha else .inr (.inr (.inr (.inl (off_zero P.H (Set.toFinite _) ha)))))

def changeHom {M N : Bimod P.alg P.alg} (f : M ⟶ N) :
    Bimod.Hom (change P l d M) (change P l d N) := by
  cases M
  cases N
  cases f with
  | mk f fl fr =>
    refine ⟨f, ?_, ?_⟩
    · dsimp only [change,datum,SubgroupDatum.alg,algebra]
      exact fl
    · dsimp only [change,datum,SubgroupDatum.alg,algebra]
      exact fr

def functor : Bimod P.alg P.alg ⥤ Bimod (B) (B) where
  obj M := change P l d M
  map f := changeHom P l d f
  map_id M := by cases M; rfl
  map_comp {M N O} f g := by cases M; cases N; cases O; cases f; cases g; rfl

/-- The identity on actions gives an equivalence preserving every homogeneous component. -/
def equivalence : Bimod P.alg P.alg ≌ Bimod (B) (B) where
  functor := functor P l d
  inverse := functor (datum P l d) h d.symm
  unitIso := NatIso.ofComponents (fun M => by cases M; exact Iso.refl _) (by
    intro M N f
    cases M; cases N; cases f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun M => by cases M; exact Iso.refl _) (by
    intro M N f
    cases M; cases N; cases f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp M := by cases M; exact Category.id_comp _

end Agree
end CatLib.GroupIndicator
