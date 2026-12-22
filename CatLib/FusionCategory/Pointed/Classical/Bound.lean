/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:15:07 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Reconstruction

/-! # Counting involutions to obstruct a representation orbit -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Total
open CategoryTheory MonoidalCategory Pushforward
open scoped TensorProduct Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [Group G]
local notation "V" I => TwistedGradedVec (fun _ _ _ : I => (1 : kˣ)) (TwistedGradedVec.SubgroupDatum.trivialTwist k I)
local notation "D" I => Discrete I ⥤ ModuleCat k
local instance (Γ : Type) [Group Γ] : MonoidalCategoryStruct (D Γ) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct

open TwistedGradedVec SubgroupDatum Functor.LaxMonoidal
local notation "f₀" => (1 : G →* Unit)
local notation "w" => (fun _ _ _ : Unit => (1 : kˣ))
local notation "U" => Untwisted k G
local notation "C" => Center (Untwisted k G)
open ConjugationAction
local notation "A" => fiber k G
local notation "h₀" => trivialTwist k G

open DoubleTriple
open scoped IsMulCommutative
variable (H : Subgroup G) [H.Normal] [IsMulCommutative H]
local notation "P" => diagonal kˣ H
local notation "n₀" => trivial_normalized (𝕜 := k) G

open Tannaka FusionCenter FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option synthInstance.maxSize 4096
variable [Fintype G]
local notation "R" => DoubleTriple.regularObject (P) (h₀) (n₀)
local notation "L" => DoubleTriple.subcategory (h₀) (P)
local notation "Rep" => FDRep k G

variable [IsAlgClosed k] [CharZero k]

/-- In a copy of Rep(G), weighted transports that square to the identity
are bounded in number by the solutions of g² = 1 in G. -/
theorem involution_bound (s : RepCopy (𝕜 := k) (G := G) (L))
    {I : Type} (x : I → G) (χ : I → G → kˣ)
    (one : ∀ i, χ i 1 = 1)
    (mul : ∀ i, ∀ a ∈ H, ∀ b ∈ H, χ i (a*b) = χ i a * χ i b)
    (sq : ∀ i, x i * x i ∈ H)
    (v : ∀ i, ∀ a ∈ H, χ i a * χ i (rightConjugation (x i) a) = 1)
    (sep : ∀ i j, x i * x j ∈ H → x i = x j)
    (inj : ∀ i j, x i = x j → (∀ a ∈ H, χ i a = χ j a) → i = j) :
    Nat.card I ≤ Nat.card {g : G // g*g=1} := by
  obtain ⟨F,br,ad,lin,full,faith,d⟩ := s
  have mem (X : Rep) : (P).objects (h₀) (F.obj X) := by
    rw [← (P).subcategory_property (h₀) (n₀),d]
    exact ⟨X,⟨Iso.refl _⟩⟩
  obtain ⟨e⟩ := recover H F mem
  let := symmetricFusionStructure k G
  let a (i : I) : TensorAut (F ⋙ (A)) :=
    letI := restricted H F mem (g := x i) (one i) (mul i)
    asTensorAut (F.whiskerLeft (shift (x i) (χ i)))
  have t (i : I) : a i * a i = 1 := by
    apply TensorAut.ext
    intro X
    exact square H (mem X) (sq i) (v i)
  let f (i : I) : {g : G // g*g=1} := ⟨e (a i),by rw [← map_mul,t,map_one]⟩
  apply Nat.card_le_card_of_injective f
  intro i j h
  have eq : a i = a j := e.injective (congrArg Subtype.val h)
  obtain ⟨Y,⟨u⟩⟩ := (d (R)).mp (by
    rw [(P).subcategory_property (h₀) (n₀)]
    exact (P).regular_mem (h₀) (n₀))
  have q : (shift (x i) (χ i)).app (R) = (shift (x j) (χ j)).app (R) := by
    apply (cancel_epi ((A).map u.hom)).mp
    rw [(shift (x i) (χ i)).naturality,(shift (x j) (χ j)).naturality]
    exact congrArg (fun b => (TensorAut.plain b).hom.app Y ≫ (A).map u.hom) eq
  have p := sep i j (separate_cosets H (one i) (one j) (by
    rw [q]; exact square H ((P).regular_mem (h₀) (n₀)) (sq j) (v j)))
  rw [p] at q
  exact inj i j p (separate_weights H q)

end CatLib.GradedVec.Total