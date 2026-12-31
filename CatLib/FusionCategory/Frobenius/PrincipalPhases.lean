/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:04:19 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PhaseIndependence
public import Mathlib.Algebra.Group.UniqueProds.VectorSpace

/-! # Principal units with expanding logarithms

The logarithm of a normalized phase is a sum of positive modes minus
its initial value. This determines the phase from its slope.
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

abbrev LogSeq (κ : ℂ ≃+* PadicAlgCl ℓ) (u : Samples) : Samples := fun j => coord κ (u j)

abbrev values (f : ℕ → ℂˣ) : Samples := fun j => f j

structure Phase (κ : ℂ ≃+* PadicAlgCl ℓ) (u : Samples) : Prop where
  near : ∀ j, Near κ (u j)
  modes : ∃ v ∈ positive κ, ∀ j, coord κ (u j) = v j - v 0

theorem Phase.initial (h : Phase κ u) : u 0 = 1 := by
  obtain ⟨v,_,t⟩ := h.modes
  exact ((h.near 0).unique near_one).mp (by rw [t,sub_self,coord_one])

theorem phase_one : Phase κ 1 :=
  ⟨fun _ => near_one,0,Submodule.zero_mem _,fun j => by rw [Pi.one_apply,coord_one]; simp⟩

theorem Phase.mul (h : Phase κ u) (k : Phase κ v) : Phase κ (u*v) := by
  obtain ⟨a,p,t⟩ := h.modes
  obtain ⟨b,q,w⟩ := k.modes
  refine ⟨fun j => (h.near j).mul (k.near j),a+b,Submodule.add_mem _ p q,fun j => ?_⟩
  rw [Pi.mul_apply,(h.near j).add (k.near j),t,w,Pi.add_apply,Pi.add_apply]
  abel

theorem Near.inv {x : ℂ} (h : Near κ x) : Near κ x⁻¹ := by
  simpa only [one_div] using (near_one (κ := κ)).div h

theorem Near.neg {x : ℂ} (h : Near κ x) : coord κ x⁻¹ = -coord κ x := by
  simpa only [one_div,coord_one,zero_sub] using (near_one (κ := κ)).sub h

theorem Phase.inv (h : Phase κ u) : Phase κ u⁻¹ := by
  obtain ⟨a,p,t⟩ := h.modes
  refine ⟨fun j => (h.near j).inv,-a,Submodule.neg_mem _ p,fun j => ?_⟩
  rw [Pi.inv_apply,(h.near j).neg,t,Pi.neg_apply,Pi.neg_apply]
  abel

theorem Phase.has_slope (h : Phase κ u) :
    ∃ w ∈ positive κ, Slope κ (LogSeq κ u) w := by
  obtain ⟨a,p,t⟩ := h.modes
  obtain ⟨w,q,s⟩ := modes_slope p
  have e : LogSeq κ u = a - (fun _ => a 0) := funext t
  rw [e]
  exact ⟨w,q,by simpa only [sub_zero] using s.sub (Slope.constant _)⟩

theorem Phase.determined (h : Phase κ u) (k : Phase κ v) {w : Samples}
    (p : Slope κ (LogSeq κ u) w) (q : Slope κ (LogSeq κ v) w) : u = v := by
  obtain ⟨a,i,t⟩ := h.modes
  obtain ⟨b,j,r⟩ := k.modes
  have aux {c e : Samples} (hc : ∀ n, coord κ (c n) = e n - e 0)
      (sc : Slope κ (LogSeq κ c) w) : Slope κ e w := by
    have z : LogSeq κ c = e - (fun _ => e 0) := funext hc
    simpa only [z,sub_add_cancel,add_zero] using sc.add (Slope.constant (e 0))
  have eq := positive_inj (Submodule.sub_mem _ i j)
    (by simpa only [sub_self] using (aux t p).sub (aux r q))
  ext1 n
  exact ((h.near n).unique (k.near n)).mp (by rw [t,r,sub_eq_zero.mp eq])

def phases (κ : ℂ ≃+* PadicAlgCl ℓ) : Subgroup (ℕ → ℂˣ) where
  carrier := {f | Phase κ (values f)}
  one_mem' := phase_one
  mul_mem' h k := Phase.mul h k
  inv_mem' {f} h := by
    change Phase κ (values f⁻¹)
    rw [show values f⁻¹ = (values f)⁻¹ from funext fun _ => Units.val_inv_eq_inv_val _]
    exact Phase.inv h

variable (κ)
def sample : phases κ →* Samples where
  toFun f := values f.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem phase (f : phases κ) : Phase κ (sample κ f) := f.property

theorem sample_injective : Injective (sample κ) := by
  intro f g h
  exact Subtype.ext (funext fun j => Units.ext (congrFun h j))

def logs : phases κ →ₙ* Multiplicative Samples where
  toFun f := .ofAdd (LogSeq κ (sample κ f))
  map_mul' f g := congrArg Multiplicative.ofAdd
    (show LogSeq κ (sample κ (f*g)) = LogSeq κ (sample κ f) + LogSeq κ (sample κ g) from
      funext fun j => ((phase κ f).near j).add ((phase κ g).near j))

theorem logs_injective : Injective (logs κ) := by
  intro f g h
  apply sample_injective κ
  exact funext fun j => (((phase κ f).near j).unique ((phase κ g).near j)).mp
    (congrFun (congrArg Multiplicative.toAdd h) j)

instance : UniqueProds (phases κ) :=
  UniqueProds.of_injective_mulHom _ (logs_injective κ) inferInstance

theorem sample_independent : LinearIndependent ℂ (sample κ) := by
  choose w p t using fun f => (phase κ f).has_slope
  apply independence (κ := κ) (L := w)
  · exact fun f => Slope.of_log (phase κ f).near (t f)
  · exact p
  · intro f g e
    exact sample_injective κ ((phase κ f).determined (phase κ g) (t f) (e.symm ▸ t g))
  · exact fun f j => ((phase κ f).near j).ne

end CatLib.Frobenius.Growth.Torus
