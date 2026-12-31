/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:46:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReturningSheets
public import CatLib.FusionCategory.Frobenius.WeightedWords

/-! # Induction from the finite cover, with coordinates on every sheet. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module
namespace Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  (D : Chart x G)


abbrev Sheets := F ⧸ D.sheet
def base : D.Sheets := ↑(1 : F)
def rep (i : D.Sheets) : F := if i = D.base then 1 else i.out

@[simp] theorem base_rep : D.rep D.base = 1 := ite_eq_left rfl

@[simp] theorem rep_class (i : D.Sheets) : (↑(D.rep i) : D.Sheets) = i := by
  unfold rep
  split
  · rename_i e; exact e.symm
  exact i.out_eq'

theorem smul_class (g h : F) : g • (↑h : D.Sheets) = ↑(g*h) := rfl

theorem step_mem (g : F) (i : D.Sheets) :
    (D.rep i)⁻¹ * g * D.rep (g⁻¹ • i) ∈ D.sheet := by
  rw [mul_assoc]
  apply QuotientGroup.eq.mp
  rw [← smul_class,rep_class,rep_class,smul_inv_smul]

def step (g : F) (i : D.Sheets) : G :=
  D.map ⟨_,D.step_mem g i⟩

@[simp] theorem step_one (i : D.Sheets) : D.step 1 i = 1 := by
  unfold step
  have e : (⟨_,D.step_mem 1 i⟩ : D.sheet) = 1 := Subtype.ext (by
    change _ * _ * _ = (1 : F)
    simp)
  rw [e,map_one]

theorem step_mul (g h : F) (i : D.Sheets) :
    D.step (g*h) i = D.step g i * D.step h (g⁻¹ • i) := by
  unfold step
  rw [← map_mul]
  apply congrArg D.map
  apply Subtype.ext
  simp only [Subgroup.coe_mul,mul_inv_rev,mul_smul]
  group

def action (ρ : Representation ℂ G V) : Representation ℂ F (D.Sheets → V) where
  toFun g := LinearMap.pi fun i => ρ (D.step g i) ∘ₗ LinearMap.proj (g⁻¹ • i)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [step_mul,mul_inv_rev,mul_smul]

theorem at_sheet (ρ : Representation ℂ G V) (g : F) (v : D.Sheets → V) (i : D.Sheets) :
    D.action ρ g v i = ρ (D.step g i) (v (g⁻¹ • i)) := rfl

theorem at_base (ρ : Representation ℂ G V) (h : D.sheet) (v : D.Sheets → V) :
    D.action ρ h.val v D.base = ρ (D.map h) (v D.base) := by
  have hs : h.val⁻¹ • D.base = D.base := by
    rw [base,smul_class,mul_one]
    exact (QuotientGroup.eq.mpr (by rw [inv_one,one_mul]; exact inv_mem h.property)).symm
  have b : D.step h.val D.base = D.map h := by
    apply congrArg D.map
    apply Subtype.ext
    change (D.rep _)⁻¹ * _ * D.rep _ = h.val
    rw [hs,base_rep,inv_one,one_mul,mul_one]
  rw [at_sheet,b,hs]

theorem finite_order (ρ : Representation ℂ G V) :
    ∃ k : ℕ, 0 < k ∧ D.action ρ x ^ k = 1 := by
  let τ := MulAction.toPermHom F D.Sheets
  let k := orderOf (τ x)
  have a (i : D.Sheets) : (x^k)⁻¹ • i = i := by
    change τ _ i = _
    rw [map_inv,map_pow,pow_orderOf_eq_one,inv_one]
    rfl
  refine ⟨k,orderOf_pos _,?_⟩
  rw [← map_pow]
  apply LinearMap.ext
  intro v
  funext i
  have s : D.step (x^k) i = 1 := by
    apply D.kill _ (D.rep i)⁻¹ k
    change (D.rep i)⁻¹ * x^k * D.rep _ = _
    rw [a,inv_inv]
  rw [at_sheet,a,s,map_one]
  rfl

end Chart

end CatLib.Frobenius.Pencil
