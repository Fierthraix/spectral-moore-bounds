module

public import WideSlicesDefs

/-!
# Every grid is recovered after the residue restrictions
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

variable {C : ℝ} {k a b u y v x i j d m : ℕ} {f : Bool}

theorem pre_mem (G : Grid k a b u y v x) :
    (high x v,high x y) ∈ pre false (signA k a b) (signB b) x (v%x,y%x) := by
  have hx := G.pos.2.2.2
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hx),mem_range.mpr (Nat.mod_lt _ hx)⟩,?_⟩
  intro p hp _ h₂
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp'⟩
  have hv := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((reduce_u hx G.det).of_dvd hd)
  have hy := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((Nat.mod_modEq y x).of_dvd hd)
  change middlePass _ _ p (↑(firstU x (v%x,y%x)+high x v*(y%x)+high x y*(v%x):ℕ)) (y%x:ℕ)
  rw [←hv,hy]
  exact ⟨G.middle p hd h₂,G.second p hd h₂⟩

theorem quot_lt {r t : ℕ} (hr : r ≤ 4*2^t*m) : r/m^2 < axis m t := by
  by_cases hm : m=0
  · simp [hm,axis]
  unfold axis
  rw [sq,← Nat.div_div_eq_div_mul]
  apply Nat.lt_succ_of_le
  apply Nat.div_le_div_right
  exact (Nat.div_le_div_right hr).trans (by rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)])

theorem Scale.ranges (_G : Grid k a b u y v x) (H : Scale f i j d u y v x) :
    (if f then u else v) / (sm f x y)^2 < axis (sm f x y) d ∧
    bg f x y / (sm f x y)^2 < axis (sm f x y) j := by
  constructor
  · apply quot_lt
    cases f
    · change v ≤ 4*2^d*x
      exact H.other.le.trans (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega))
    · change u ≤ 4*2^d*y
      exact H.ratio'.le.trans (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega))
  · apply quot_lt
    apply H.large'.le.trans
    apply le_trans _ (Nat.mul_le_mul_left _ H.small)
    rw [pow_succ,pow_add]
    rw [mul_comm (2^i),mul_right_comm]
    nlinarith [Nat.zero_le (2^j*2^i)]

theorem cover (hC : 0<C) (hi : 2*i+2 ≤ min j d) :
    degrees C f i j d ⊆ (Ico (2^i) (2^(i+1))).biUnion (slices C f j d) := by
  intro k hk
  obtain ⟨_,ho,a,b,u,y,v,x,G,H⟩ := mem_filter.mp hk
  have hm := mem_Ico.mpr ⟨H.small,H.small'⟩
  have hx := G.pos.2.2.2
  have hy := G.pos.2.1
  have hsize := (axis_size i j d _ hi hm).2.2
  have hr := Scale.ranges G H
  refine mem_biUnion.mpr ⟨_,hm,?_⟩
  rw [slices,mem_biUnion]
  refine ⟨(signA k a b,signB b),?_,?_⟩
  · simp only [signs,mem_product,mem_insert,mem_singleton]
    exact ⟨signed _,signed _⟩
  cases f <;> simp only [sm,bg,Bool.false_eq_true,↓reduceIte] at hsize hr ⊢
  · refine mem_biUnion.mpr ⟨_,initial_mem false x v y u hx G.det,mem_biUnion.mpr
      ⟨_,pre_mem G,mem_image.mpr ⟨(v/x^2,y/x^2),?_,?_⟩⟩⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hr.1,mem_range.mpr hr.2⟩,
        shift_cost G hC ho false _ _ x _ _ _ _ (Nat.div_le_self _ _) hsize
          ⟨rfl,expansion x v,expansion x y⟩⟩
    · simp only [decode,Bool.false_eq_true,↓reduceIte,← expansion,← G.det,
        Nat.mul_div_cancel _ hx,G.degree]
  · refine mem_biUnion.mpr ⟨_,initial_mem true y u x v hy G.det,mem_biUnion.mpr
      ⟨(high y u,high y x),?_,mem_image.mpr ⟨(u/y^2,x/y^2),?_,?_⟩⟩⟩
    · exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hy),mem_range.mpr (Nat.mod_lt _ hy)⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hr.1,mem_range.mpr hr.2⟩,
        shift_cost G hC ho true _ _ y _ _ _ _ (Nat.div_le_self _ _) hsize
          ⟨rfl,expansion y u,expansion y x⟩⟩
    · simp only [decode,↓reduceIte,← expansion,G.degree]

end
end MooreDensity.DetBox.Wide

