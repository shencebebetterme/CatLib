/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:06:30 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TorsionCharacters

/-! # Normalizing expanding characters at the initial sample

On the subgroup with no constant logarithmic term, normalization is
injective. Extend the inverse initial value from this subgroup to the
whole phase group by divisibility of the complex units.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "K" => PadicAlgCl ℓ
variable {u v : Samples} {f g : ℕ → ℂˣ}


structure Expanding (κ : ℂ ≃+* PadicAlgCl ℓ) (u : Samples) : Prop where
  near : ∀ j, Near κ (u j)
  modes : LogSeq κ u ∈ positive κ

theorem expanding_one : Expanding κ 1 := by
  refine ⟨fun _ => near_one,?_⟩
  rw [show LogSeq κ 1 = 0 from funext fun _ => coord_one]
  exact Submodule.zero_mem _

theorem Expanding.mul (h : Expanding κ u) (k : Expanding κ v) : Expanding κ (u*v) := by
  refine ⟨fun j => (h.near j).mul (k.near j),?_⟩
  rw [show LogSeq κ (u*v) = LogSeq κ u + LogSeq κ v from
    funext fun j => (h.near j).add (k.near j)]
  exact Submodule.add_mem _ h.modes k.modes

theorem Expanding.inv (h : Expanding κ u) : Expanding κ u⁻¹ := by
  refine ⟨fun j => (h.near j).inv,?_⟩
  rw [show LogSeq κ u⁻¹ = -LogSeq κ u from funext fun j => (h.near j).neg]
  exact Submodule.neg_mem _ h.modes

theorem Expanding.normalize (h : Expanding κ u) : Phase κ (fun j => u j / u 0) :=
  ⟨fun j => (h.near j).div (h.near 0),_,h.modes,fun j => (h.near j).sub (h.near 0)⟩

theorem Expanding.ratio (h : Expanding κ u) (k : Expanding κ v)
    (e : ∀ j, u j / u 0 = v j / v 0) : u = v := by
  have a : LogSeq κ u - LogSeq κ v = fun _ => coord κ (u 0) - coord κ (v 0) := by
    ext1 j
    have t := congrArg (coord κ) (e j)
    rw [(h.near j).sub (h.near 0),(k.near j).sub (k.near 0)] at t
    change coord κ (u j) - coord κ (v j) = _
    rw [sub_eq_iff_eq_add.mp t]
    abel
  have z := positive_inj (Submodule.sub_mem _ h.modes k.modes)
    (by rw [a]; exact Slope.constant _)
  exact funext fun j => ((h.near j).unique (k.near j)).mp (congrFun (sub_eq_zero.mp z) j)

def expanding (κ : ℂ ≃+* PadicAlgCl ℓ) : Subgroup (ℕ → ℂˣ) where
  carrier := {f | Expanding κ (values f)}
  one_mem' := expanding_one
  mul_mem' h k := Expanding.mul h k
  inv_mem' {f} h := by
    change Expanding κ (values f⁻¹)
    rw [show values f⁻¹ = (values f)⁻¹ from funext fun _ => Units.val_inv_eq_inv_val _]
    exact Expanding.inv h

variable (κ)

def normalize : expanding κ →* phases κ where
  toFun f := ⟨fun j => f.val j / f.val 0,by
    change Phase κ (fun j => ((f.val j / f.val 0 : ℂˣ) : ℂ))
    simp only [Units.val_div_eq_div_val]
    exact Expanding.normalize f.property⟩
  map_one' := Subtype.ext (funext fun _ => div_one _)
  map_mul' f g := Subtype.ext (funext fun _ => mul_div_mul_comm _ _ _ _)

theorem normalized (f : expanding κ) (j : ℕ) :
    sample κ (normalize κ f) j = (f.val j : ℂ) / (f.val 0 : ℂ) :=
  Units.val_div_eq_div_val _ _

theorem normalize_injective : Injective (normalize κ) := by
  intro f g e
  have eq := Expanding.ratio f.property g.property (fun j => by
    simpa only [normalized] using congrFun (congrArg (sample κ) e) j)
  exact Subtype.ext (funext fun j => Units.ext (congrFun eq j))

def initialInverse : expanding κ →* ℂˣ where
  toFun f := (f.val 0)⁻¹
  map_one' := inv_one
  map_mul' _ _ := mul_inv _ _

theorem remove_initial :
    ∃ w : phases κ →* ℂˣ, ∀ f : expanding κ, w (normalize κ f) = (f.val 0)⁻¹ :=
  continue_hom unit_divisible (normalize_injective κ) (initialInverse κ)

def offset := (remove_initial κ).choose

theorem offset_eq (f : expanding κ) : offset κ (normalize κ f) = (f.val 0)⁻¹ :=
  (remove_initial κ).choose_spec f

end CatLib.Frobenius.Growth.Torus
