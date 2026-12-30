/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.SkewFamily.FirstLayer
public import CatLib.HopfAlgebra.DiagonalNichols.CartanType
public import CatLib.HopfAlgebra.DiagonalNichols.SerreElement
public import CatLib.HopfAlgebra.SkewFamily.Linking.Basic

@[expose] public section
set_option maxHeartbeats 800000

/-! # Linking skew primitives of finite Cartan type -/

noncomputable section

namespace CatLib.HopfCohomology.Pointed

variable {k Γ ι : Type*} [Field k] [CommGroup Γ]

section Transport

variable [Fintype ι] [DecidableEq ι] {q q' : ι → ι → k}

/-- **A braiding with the same diagram has the same datum**, with the same orders of the roots. -/
theorem CartanTypeDatum.exists_of_hasSameDiagram (T : CartanTypeDatum q)
    (hq : IsLargeBraiding q') (h : HasSameDiagram q' q) :
    ∃ T' : CartanTypeDatum q', T'.C = T.C ∧ ∏ r, T'.rootOrder r = ∏ r, T.rootOrder r := by
  refine ⟨{
    T with
    cartan_eq := T.cartan_eq.trans (Matrix.ext fun i j => by
      simp only [stringMatrix, Matrix.of_apply, h.stringLength_eq])
    large := hq
    diag_ne_one := fun i => h.1 i ▸ T.diag_ne_one i
    isCartan :=
      { T.isCartan with edge := fun i j => by rw [h.2, T.isCartan.edge, h.1] }
    diag := fun i => (h.1 i).trans (T.diag i)
    orderOf_ζ := fun i => (T.orderOf_ζ i).trans (congrArg orderOf (h.1 i).symm) }, rfl, ?_⟩
  exact Finset.prod_congr rfl fun r _ => congrArg orderOf (h.1 _)

end Transport

variable {A : Type*} [Ring A] [Bialgebra k A]

namespace SkewFamily

/-- A family contained in another one has the same strings. -/
theorem string_eq_of_embedding {κ : Type*} (F : SkewFamily k A Γ ι) (F' : SkewFamily k A Γ κ)
    (e : ι → κ) (he : ∀ i, F'.x (e i) = F.x i ∧ F'.g (e i) = F.g i ∧ F'.χ (e i) = F.χ i)
    (i j : ι) (n : ℕ) : F'.string (e i) (e j) n = F.string i j n := by
  have hq : ∀ a b, F'.braiding (e a) (e b) = F.braiding a b := fun a b => by
    simp only [Datum.braiding, (he a).2.1, (he b).2.2]
  induction n with
  | zero => rw [string_zero, string_zero, (he j).1]
  | succ n ih => rw [string_succ, string_succ, ih, (he i).1, hq, hq]

variable [Fintype ι] [DecidableEq ι] [IsAlgClosed k] [CharZero k] [Finite Γ] [FiniteDimensional k A]

/-- **Serre and linking relations of any family** in a finite-dimensional bialgebra. -/
theorem exists_string_eq_smul (hΓ : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)
    (F : SkewFamily k A Γ ι) (T : CartanTypeDatum F.braiding) {i j : ι} (hij : i ≠ j) :
    (T.C.A i j < 0 → F.string i j (1 - T.C.A i j).toNat = 0) ∧
      ∃ c : k, F.string i j ((-T.C.A i j).toNat + 1) =
          c • (1 - F.group (F.g i ^ ((-T.C.A i j).toNat + 1) * F.g j)) ∧
        (F.χ i ^ ((-T.C.A i j).toNat + 1) * F.χ j ≠ 1 →
          F.string i j ((-T.C.A i j).toNat + 1) = 0) := by
  have := Fintype.ofFinite Γ
  let e₀ := Fintype.equivFin ι
  let F₁ : SkewFamily k A Γ (Fin (Fintype.card ι)) :=
    { g := F.g ∘ e₀.symm
      χ := F.χ ∘ e₀.symm
      group := F.group
      isGroupLikeElem := F.isGroupLikeElem
      x := F.x ∘ e₀.symm
      skew := fun _ => F.skew _
      group_mul_x := fun a _ => F.group_mul_x a _
      linearIndependent := by
        have h := F.linearIndependent.comp _
          ((Equiv.refl Γ).sumCongr ((Equiv.refl Γ).prodCongr e₀.symm)).injective
        convert h using 1
        ext (a | ⟨a, b⟩) <;> rfl }
  obtain ⟨m, F', e₁, hg, hmax, hx⟩ := F₁.exists_maximal
  have := F'.moduleFinite_nullQuotient
  obtain ⟨T'⟩ := CartanTypeDatum.nonempty (F'.toDatum.isLargeBraiding hΓ)
  have he : ∀ a, F'.x (e₁ (e₀ a)) = F.x a ∧ F'.g (e₁ (e₀ a)) = F.g a ∧
      F'.χ (e₁ (e₀ a)) = F.χ a := fun a => by simpa [F₁] using hx (e₀ a)
  have hq : ∀ a b, F'.braiding (e₁ (e₀ a)) (e₁ (e₀ b)) = F.braiding a b := fun a b => by
    simp only [Datum.braiding, (he a).2.1, (he b).2.2]
  have hinj : e₁ (e₀ i) ≠ e₁ (e₀ j) := fun h => hij (e₀.injective (e₁.injective h))
  have ha : T'.C.A (e₁ (e₀ i)) (e₁ (e₀ j)) = T.C.A i j := by
    simp [T'.cartan_eq, T.cartan_eq, stringMatrix, stringLength, hij, hinj, hq]
  have hs := F.string_eq_of_embedding F' _ he i j
  refine ⟨fun hneg => ?_, ?_⟩
  · have h := hmax.string_eq_zero T'.large T'.isCartan T'.mul_le T'.diag_ne_one
      (i := e₁ (e₀ i)) (j := e₁ (e₀ j)) (ha.symm ▸ hneg)
    rwa [ha, hs] at h
  · obtain ⟨c, hc, hc0⟩ :=
      hmax.exists_string_eq_smul T'.large T'.isCartan T'.mul_le T'.diag_ne_one hinj
    rw [ha, hs, (he i).2.1, (he j).2.1, hg] at hc
    rw [ha, hs, (he i).2.2, (he j).2.2] at hc0
    exact ⟨c, hc, hc0⟩

end SkewFamily

end CatLib.HopfCohomology.Pointed

end

noncomputable section

open FreeAlgebra

namespace CatLib.HopfCohomology.Pointed

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

namespace CartanTypeDatum

variable {q : ι → ι → k} (T : CartanTypeDatum q)

/-- The Serre elements inside the components. -/
def serreRelations : Set (FreeAlgebra k ι) :=
  {u | ∃ i j, i ≠ j ∧ component T.C i = component T.C j ∧
    u = adString q i j (T.C.serreExp i j)}

/-- The exponent of a Serre element and its equation. -/
theorem serre_equation {i j : ι} (hij : i ≠ j) :
    T.C.serreExp i j = (-T.C.A i j).toNat + 1 ∧
      q i i ^ (-T.C.A i j).toNat * (q i j * q j i) = 1 := by
  refine ⟨?_, T.isCartan.pow_mul_edge T.large hij⟩
  have := T.C.offDiag_nonpos i j hij
  rw [QuantumGroup.CartanDatum.serreExp]
  omega

variable {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι}

/-- The linking with given scalars. -/
def linking (T : CartanTypeDatum D.braiding) (lam : ι → ι → k)
    (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1) : Linking D where
  comp := component T.C
  lam := lam
  rel := T.serreRelations
  edge _ _ h := T.edge_of_component_ne h
  linked := hlam
  rel_comp := by
    rintro u ⟨i, j, -, hc, rfl⟩
    exact ⟨component T.C j, by simp [scaleHom_adString, hc]⟩
  rel_scale := by
    rintro u ⟨i, j, -, -, rfl⟩ c
    exact ⟨_, scaleHom_adString _ i c j _⟩
  rel_zero := by
    rintro u ⟨i, j, -, -, rfl⟩
    simp [scaleHom_adString]
  rel_leftD := by
    rintro u ⟨i, j, hij, -, rfl⟩ l
    obtain ⟨e, h⟩ := T.serre_equation hij
    rw [e, leftD_adString_succ_eq_zero D.braiding hij h]
  rel_rightD := by
    rintro u ⟨i, j, hij, -, rfl⟩ l
    obtain ⟨e, h⟩ := T.serre_equation hij
    rw [e, rightD_adString_succ_eq_zero D.braiding hij h]

variable {A : Type*} [Ring A] [Bialgebra k A] {F : SkewFamily k A Γ ι} [IsAlgClosed k] [CharZero k]
  [Finite Γ] [FiniteDimensional k A] (hΓ : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)

include hΓ in
/-- **Serre relations inside the components.** -/
theorem lift_eq_zero_of_mem_serreRelations (T : CartanTypeDatum F.braiding)
    {u : FreeAlgebra k ι} (hu : u ∈ T.serreRelations) : lift k F.x u = 0 := by
  obtain ⟨i, j, hij, hc, rfl⟩ := hu
  change F.string i j _ = 0
  obtain ⟨hserre, c, -, h⟩ := F.exists_string_eq_smul hΓ T hij
  rcases (T.C.offDiag_nonpos i j hij).eq_or_lt with h0 | h0
  · rw [(T.serre_equation hij).1, h fun e => chi_mul_chi_ne_one T hc h0 (MonoidHom.ext fun a => by
      simpa [h0] using DFunLike.congr_fun e a)]
  · rw [(T.serre_equation hij).1, show (-T.C.A i j).toNat + 1 = (1 - T.C.A i j).toNat by
      omega]
    exact hserre h0

include hΓ in
/-- The scalars of the linking relations of a family. -/
theorem exists_linkingScalars (T : CartanTypeDatum F.braiding) :
    ∃ lam : ι → ι → k, (∀ a b, lam a b ≠ 0 → F.χ a * F.χ b = 1) ∧
      ∀ i j, component T.C i < component T.C j →
        F.x i * F.x j - F.braiding i j • (F.x j * F.x i) =
          lam i j • (1 - F.group (F.g i * F.g j)) := by
  classical
  have key : ∀ i j, component T.C i < component T.C j → ∃ c : k,
      (c ≠ 0 → F.χ i * F.χ j = 1) ∧
        F.x i * F.x j - F.braiding i j • (F.x j * F.x i) =
          c • (1 - F.group (F.g i * F.g j)) := by
    intro i j hlt
    have hij : i ≠ j := fun e => hlt.ne (congrArg _ e)
    have h0 := cartan_eq_zero_of_component_ne hlt.ne
    obtain ⟨-, c, hc, hzero⟩ := F.exists_string_eq_smul hΓ T hij
    simp only [h0, neg_zero, Int.toNat_zero, zero_add, pow_one, SkewFamily.string_succ,
      SkewFamily.string_zero, pow_zero, one_mul] at hc hzero
    by_cases hχ : F.χ i * F.χ j = 1
    · exact ⟨c, fun _ => hχ, hc⟩
    · exact ⟨0, fun h => absurd rfl h, by
        rw [hzero fun e => hχ (MonoidHom.ext fun a => by simpa using DFunLike.congr_fun e a),
          zero_smul]⟩
  choose! lam hlam heq using key
  refine ⟨fun i j => if component T.C i < component T.C j then lam i j else 0, fun a b h => ?_,
    fun i j hlt => by simp only [ite_eq_left hlt]; exact heq i j hlt⟩
  by_cases hlt : component T.C a < component T.C b
  · exact hlam a b hlt (by simpa [hlt] using h)
  · simp [hlt] at h

include hΓ in
/-- **A family realises a linking** at every level above the components. -/
theorem exists_isRealisation (T : CartanTypeDatum F.braiding) :
    ∃ (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → F.χ a * F.χ b = 1),
      (T.linking lam hlam).IsRealisation (Nat.card ι) F.group F.x := by
  obtain ⟨lam, hlam, heq⟩ := exists_linkingScalars hΓ T
  exact ⟨lam, hlam,
    { K_mul := F.group_mul_x
      rel := fun u hu => lift_eq_zero_of_mem_serreRelations hΓ T hu
      link := fun i j hij _ => heq i j hij
      eq_zero := fun i hi => absurd (component_lt T.C i) (not_lt.2 hi) }⟩

end CartanTypeDatum

end CatLib.HopfCohomology.Pointed
