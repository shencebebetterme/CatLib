/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:10:03 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticRows
public import CatLib.Classification.RankFive.SignedSeparation
public import CatLib.Classification.RankFive.QuadraticData

/-! # Discriminant of the two signed pairs

The nontrivial embedding permutes both two-element orbits. Thus it
fixes the determinant. This gives the
quadratic norm obstruction and the divisibility of the complementary
trace required in S. Palcoux, *Grothendieck rings of rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "πq" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)

local notation "L" => dimensionField C
local notation "π₂" => (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5))
open QuadraticCharacter

namespace QuadraticRows
variable (r : QuadraticRows C)
local notation "m" => r.p.profile
local notation "ρ" => r.τ.toRingEquiv

open Matrix RankFour.QuadraticConductor
open scoped Matrix

theorem χ_injective : Function.Injective r.χ :=
  (J r.γ).injective.comp r.labels.injective

theorem χ_action (i : Fin 5) (z : R) : r.τ (r.χ i z) = r.χ (π₂ i) z := by
  unfold χ
  rw [← r.action]
  exact r.p.character_comm r.sep _ _ _ _

theorem four_codegree :
    ∃ g : ℕ, 0 < g ∧ r.codeg 4 = (g:ℝ) := by
  obtain ⟨g,pos,h⟩ := signed_codegree_of_fixed (r.labels 4) r.fixed
  refine ⟨g,pos,Complex.ofReal_injective ?_⟩
  rw [r.codeg_eq,χ,r.fixed,h,Complex.ofReal_natCast]

theorem four_ratio :
    ∃ g : ℕ, 0 < g ∧ r.a 4 = (g:ℝ) :=
  r.p.ratio_of_fixed (r.labels 4) r.fixed

theorem codegree_dvd (i : Fin 5) : IsIntegral ℤ ((r.codeg 0 : ℂ) / r.codeg i) := by
  rw [r.codeg_eq,r.codeg_eq,χ,χ,characterPerm_apply,characterPerm_apply,
    ← signedQuotientCodegree_conjugate,← signedQuotientCodegree_conjugate,← map_div₀,r.unit]
  exact (signed_ratio_integral (r.labels i)).map r.γ.toRingHom.toIntAlgHom

/-- The complementary trace is divisible by the field discriminant. -/
theorem trace_dvd {k n : ℕ} (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ))
    (trace : (n:ℝ) = r.codeg 2 + r.codeg 3) : fundamentalDiscriminant k ∣ n := by
  refine trace_dvd_of_conjugate_rows r.pair sf large rm anti
    (fun i => r.χ 2 ((B) i)) (fun _ => r.p.character_mem r.sep _ _)
    (fun _ => signed_character_integral C _ _) ?_ ?_
  · simp only [show ∀ z : R, ρ (r.χ 2 z) = r.χ 3 z from r.χ_action 2]
    exact r.p.character_cross r.sep _ _ (r.χ_injective.ne (by decide))
  · simp only [show ∀ z : R, ρ (r.χ 2 z) = r.χ 3 z from r.χ_action 2]
    rw [← r.p.character_codegree r.sep,← r.p.character_codegree r.sep,
      ← r.codeg_eq,← r.codeg_eq]
    exact_mod_cast trace


/-- The two conjugate transpositions leave the determinant fixed. -/
theorem det_square {g n h : ℕ} (four : r.codeg 4 = (g:ℝ))
    (en : r.codeg 0 * r.codeg 1 = (n:ℝ)) (hn : r.codeg 2 * r.codeg 3 = (h:ℝ)) :
    ∃ t : ℕ, t ^ 2 = g * n * h := by
  let b := r.labels.trans (signedRowEquiv r.p.rank).symm
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => r.χ i ((B) (b j))
  have gram : M * Mᵀ = diagonal (fun i => (r.codeg i:ℂ)) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases eq : i = j
    · subst j
      rw [diagonal_apply_eq,r.codeg_eq,r.p.character_codegree r.sep]
      simp_rw [sq]
      exact b.sum_comp (fun a => r.χ i ((B) a) * r.χ i ((B) a))
    · rw [diagonal_apply_ne _ eq]
      exact (b.sum_comp (fun a => r.χ i ((B) a) * r.χ j ((B) a))).trans
        (r.p.character_cross r.sep _ _ (r.χ_injective.ne eq))
  have mem : M.det ∈ L := by
    let T : Matrix (Fin 5) (Fin 5) (L) := fun i j => ⟨M i j,r.p.character_mem r.sep (r.χ i) ((B) (b j))⟩
    have det : (T.det:ℂ) = M.det := (L).val.toRingHom.map_det T
    exact det ▸ T.det.property
  have int : IsIntegral ℤ M.det := IsIntegral.det fun i j =>
    signed_character_integral C (r.χ i) ((B) (b j))
  have fix : ρ M.det = M.det := by
    have act : r.τ.toRingHom.mapMatrix M = M.submatrix (π₂) id :=
      Matrix.ext fun i _ => r.χ_action i _
    change r.τ.toRingHom M.det = _
    rw [RingHom.map_det,act,det_permute,Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide)]
    simp
  obtain ⟨z,hz⟩ := quadratic_fixed_integer r.pair mem int fix
  have eq : (z:ℂ)^2 = (g:ℂ) * n * h := by
    have det := congrArg Matrix.det gram
    rw [det_mul,det_transpose,← sq,det_diagonal,Fin.prod_univ_five] at det
    rw [hz,det,mul_assoc _ (r.codeg 2:ℂ),← Complex.ofReal_mul,
      ← Complex.ofReal_mul,en,hn,four]
    push_cast
    ring
  have he : z^2 = (g:ℤ)*n*h := by exact_mod_cast eq
  exact ⟨z.natAbs,by simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs he⟩


/-- The codegree discriminant is a norm represented by the field. -/
theorem norm_form {k g n h : ℕ} (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ))
    (four : r.codeg 4 = (g:ℝ)) (en : r.codeg 0 * r.codeg 1 = (n:ℝ))
    (hn : r.codeg 2 * r.codeg 3 = (h:ℝ)) :
    ∃ a b z : ℕ, 0 < z ∧ a^2 = fundamentalDiscriminant k * b^2 + g * z^2 := by
  let c := fundamentalDiscriminant k
  obtain ⟨p⟩ := integerCoordinates r.pair sf large rm anti
    ((L).mul_mem (r.codeg_mem 0) (r.codeg_mem 2))
    ((r.dNumber 0).choose.mul (r.dNumber 2).choose)
  have dy : ρ ((r.codeg 0:ℂ) * r.codeg 2) = (r.codeg 1:ℂ) * r.codeg 3 := by
    rw [map_mul,show ρ (r.codeg 0:ℂ) = (r.codeg 1:ℂ) from r.codeg_action 0,
      show ρ (r.codeg 2:ℂ) = (r.codeg 3:ℂ) from r.codeg_action 2]
  have sq : (p.trace:ℂ)^2 = (c:ℂ) * (p.coeff:ℂ)^2 + 4 * n * h := by
    have rad : (Real.sqrt c:ℂ)^2 = (c:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    rw [p.sum,mul_comm (c:ℂ),← rad,← mul_pow,← p.difference,dy,
      ← Complex.ofReal_natCast n,← Complex.ofReal_natCast h,← en,← hn]
    push_cast
    ring
  have int : p.trace ^ 2 = (c:ℤ) * p.coeff ^ 2 + 4 * n * h := by exact_mod_cast sq
  have nat : p.trace.natAbs ^ 2 = c * p.coeff.natAbs ^ 2 + 4 * n * h := by
    apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ))
    push_cast
    rw [sq_abs,sq_abs,int]
  obtain ⟨t,det⟩ := r.det_square four en hn
  have gp : 0 < g := by exact_mod_cast (r.pos 4).trans_eq four
  have np : 0 < n := by exact_mod_cast (mul_pos (r.pos 0) (r.pos 1)).trans_eq en
  have hp : 0 < h := by exact_mod_cast (mul_pos (r.pos 2) (r.pos 3)).trans_eq hn
  have tp : 0 < t := Nat.pos_of_ne_zero fun ht => by
    have p : 0 < g*n*h := by positivity
    rw [← det,ht] at p
    norm_num at p
  refine ⟨g*p.trace.natAbs,g*p.coeff.natAbs,2*t,by positivity,?_⟩
  rw [mul_pow,nat,mul_pow,mul_pow,det]
  unfold c
  ring
