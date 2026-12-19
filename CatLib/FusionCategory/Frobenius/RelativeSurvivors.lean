/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:42:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeProjection
public import CatLib.FusionCategory.Frobenius.LocalElimination

/-! # Relative splitting detected by a deficient surviving span -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField

/-- The same prime is used at every depth. -/
def AtPlace (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (b : ℂ)
    (l : ℕ) (P : Ideal (Zbar)) : Prop :=
  P.IsMaximal ∧ (l : Zbar) ∈ P ∧
    ∀ (E : IntermediateField ℚ ℂ) (t : 𝓞 E),
      IsIntegral ℤ (emb E t * D s / b) → t ∈ contraction P E

variable {P : Ideal (integralClosure ℤ ℂ)}

def MovesOver (E H : IntermediateField ℚ ℂ) (P : Ideal (Zbar)) : Prop :=
  ∃ σ : A, H ≤ fixedBy σ ∧ contraction P E ≠ P.comap (conjugateEmbedding E σ)

theorem missing_row (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (le : H ≤ K n) (stay : ¬ MovesOver (K n) H P) (out : x ∉ V) :
    ∃ r : I → ℂ, (∀ y ∈ piece C n x, r y ∈ H ∧ Vanishes P (r y)) ∧
      (∑ y ∈ O n x, r y * d y) = d x :=
  relative_projection place.1.isPrime le fun _ hy σ fix =>
    local_vanish_at test place.1 place.2.2 out hy σ
      (by_contra fun ne => stay ⟨σ,fix,ne⟩)

theorem relative_generation (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (le : H ≤ K n) (stay : ¬ MovesOver (K n) H P)
    (x : I) (L : Submodule ℚ ℂ) (stable : ∀ t ∈ H, ∀ z ∈ L, t*z ∈ L)
    (support : ∀ i ∈ piece C n x, i ∈ V → d i ∈ L) :
    space (piece C n x) ≤ L := by
  have all : ∀ i ∈ O n x, d i ∈ L := by
    apply local_elimination place.1.isPrime L stable
    intro i hi
    have mem := (mem_filter.mp hi).2
    by_cases hit : i ∈ V
    · refine ⟨fun _ => 0,fun _ _ => ⟨H.zero_mem,Vanishes.zero place.1.isPrime⟩,?_⟩
      simpa using support i mem hit
    obtain ⟨c,hc,eq⟩ := missing_row test place le stay hit
    rw [(piece_eq_iff ..).mpr mem] at hc eq
    refine ⟨c,fun j hj => hc j (mem_filter.mp hj).2,?_⟩
    rw [eq,sub_self]
    exact L.zero_mem
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact all _ i.property

/-- The field of multipliers of the surviving space within this orbit. -/
def StableOn (n : ℕ) (x : I) (V : Set I) (H : IntermediateField ℚ ℂ) : Prop :=
  ∀ t ∈ H, ∀ z ∈ space (piece C n x ∩ V), t*z ∈ space (piece C n x ∩ V)

theorem relative_span (test : ScalarTest s V l b) (place : AtPlace s b l P)
    (le : H ≤ K n) (stable : StableOn n x V H)
    (stay : ¬ MovesOver (K n) H P) :
    space (piece C n x ∩ V) = orbitSpan n x := by
  refine le_antisymm (space_subset Set.inter_subset_left) ?_
  exact relative_generation test place le stay x _ stable
    fun i hi hit => member (U := piece C n x ∩ V) ⟨hi,hit⟩

def SplitsAbove (E H : IntermediateField ℚ ℂ) (l : ℕ) : Prop :=
  ∃ Q R : Ideal (𝓞 E), Q.IsPrime ∧ R.IsPrime ∧ (l : 𝓞 E) ∈ Q ∧ (l : 𝓞 E) ∈ R ∧
    Q ≠ R ∧ ∀ r : 𝓞 E, emb E r ∈ H → (r ∈ Q ↔ r ∈ R)

theorem MovesOver.splits {E : IntermediateField ℚ ℂ} (move : MovesOver E H P)
    (pm : P.IsMaximal) (mem : (l : Zbar) ∈ P) : SplitsAbove E H l := by
  obtain ⟨σ,fix,ne⟩ := move
  refine ⟨_,_,Ideal.comap_isPrime (algebraicEmbedding E) P,
    Ideal.comap_isPrime (conjugateEmbedding E σ) P,?_,?_,ne,?_⟩
  · change algebraicEmbedding E (l : 𝓞 E) ∈ P
    rwa [map_natCast]
  · change conjugateEmbedding E σ (l : 𝓞 E) ∈ P
    rwa [map_natCast]
  intro r hr
  have eq : conjugateEmbedding E σ r = algebraicEmbedding E r := Subtype.ext (fix hr)
  change _ ∈ P ↔ conjugateEmbedding E σ r ∈ P
  rw [eq]

end CatLib.Frobenius.Tower.OrbitDegree
