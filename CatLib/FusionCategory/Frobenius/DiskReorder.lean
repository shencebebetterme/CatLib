/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:35:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPaths
public import CatLib.FusionCategory.Frobenius.DiskProduct

/-! # Changing the order of the markings within four disks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {K : Type} {n m l j k : ℕ}
    {w : Fin n → I} {u v : Fin m → I}

theorem Order.compare (o : Order w u) (o' : Order w v) (p : GroupOn m)
    (hp : v ∘ endpointPerm m p = u) :
    ∃ g : stabilizer w, ∀ x : stabilizer u, ∀ y : stabilizer v,
      p * x.val = y.val * p → g * o.pull x = o'.pull y * g := by
  cases o with
  | braid u a ha =>
    cases o' with
    | braid v b hb =>
      have hg : w ∘ endpointPerm _ (b⁻¹ * p * a) = w := by
        rw [map_mul,map_mul]
        change ((w ∘ endpointPerm _ b⁻¹) ∘ endpointPerm _ p) ∘ endpointPerm _ a = w
        rw [matching_inverse hb,hp,ha]
      refine ⟨⟨_,hg⟩,fun x y eq => Subtype.ext ?_⟩
      change b⁻¹ * p * a * (a⁻¹ * x.val * a⁻¹⁻¹) = b⁻¹ * y.val * b⁻¹⁻¹ * (b⁻¹ * p * a)
      rw [inv_inv,inv_inv]
      calc
        _ = b⁻¹ * (p * x.val) * a := by group
        _ = _ := by rw [eq]; group

private theorem unit_stable (p : GroupOn m) :
    p ∈ stabilizer (fun _ : Fin m => ()) := by
  exact show (fun _ : Fin m => ()) ∘ endpointPerm _ p = (fun _ => ()) from rfl

theorem reorder {a a' : Fin m → K} {b b' : Fin l → K}
    {d d' : Fin j → K} {e e' : Fin k → K}
    (ha : content a = content a') (hb : content b = content b')
    (hd : content d = content d') (he : content e = content e') :
    ∃ p : GroupOn (m+l+j+k),
      joined a' b' d' e' ∘ endpointPerm _ p = joined a b d e ∧
      Commute (loopZero m l j k) p ∧ Commute (loopOne m l j k) p := by
  obtain ⟨x,hx⟩ := (content_eq_iff _ _).mp ha
  obtain ⟨y,hy⟩ := (content_eq_iff _ _).mp hb
  obtain ⟨z,hz⟩ := (content_eq_iff _ _).mp hd
  obtain ⟨s,hs⟩ := (content_eq_iff _ _).mp he
  let X := front (m+l+j) k (front (m+l) j (front m l x))
  let Y := front (m+l+j) k (front (m+l) j (back m l y))
  let Z := front (m+l+j) k (back (m+l) j z)
  let S := back (m+l+j) k s
  let H := inside (fun _ : Fin m => ()) (fun _ : Fin l => ())
    (fun _ : Fin j => ()) (fun _ : Fin k => ())
  have hx' : X ∈ H := .inl ⟨_,.inl ⟨_,.inl ⟨_,unit_stable x,rfl⟩,rfl⟩,rfl⟩
  have hy' : Y ∈ H := .inl ⟨_,.inl ⟨_,.inr ⟨_,unit_stable y,rfl⟩,rfl⟩,rfl⟩
  have hz' : Z ∈ H := .inl ⟨_,.inr ⟨_,unit_stable z,rfl⟩,rfl⟩
  have hs' : S ∈ H := .inr ⟨_,unit_stable s,rfl⟩
  refine ⟨X * Y * Z * S,?_,?_,?_⟩
  · rw [map_mul,map_mul,map_mul]
    change (((joined a' b' d' e' ∘ endpointPerm _ X) ∘ endpointPerm _ Y) ∘
      endpointPerm _ Z) ∘ endpointPerm _ S = _
    simp only [joined,X,Y,Z,S,match_front,match_back,hx,hy,hz,hs]
  · exact (((zero_inside hx').mul_right (zero_inside hy')).mul_right
      (zero_inside hz')).mul_right (zero_inside hs')
  · exact (((one_inside hx').mul_right (one_inside hy')).mul_right
      (one_inside hz')).mul_right (one_inside hs')

end CatLib.Frobenius.Disk
