module

public import TypicalDensity

/-!
# A structural alternative for maxima at arbitrary integer degrees
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open SharpMoore SharpMoore.General MooreGeometry Filter
open scoped Topology

def Typical (F k : ℕ) : Prop :=
  ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
    ((n=2*k^2 ∧ (k%4=0 ∨ k%4=3) ∧ AffineBlocks k) ∨
    F*n < 2*(F*(k*(k-1))+k) ∨
    (k%4=3 ∧ ∃ a, 1 ≤ a ∧ a < k-1 ∧ k ≤ F*a ∧
      n=2*(k*(k-1)+a) ∧ Pythagorean k a))

theorem typical_pointwise {F k : ℕ} (hk : 17 ≤ k) (h : ¬atypical F k)
    (ht : ¬((k%4=1 ∨ k%4=2) ∧ 17 ≤ k ∧
      IsGreatest (sortedOrders k (Real.sqrt k)) (2*k^2))) : Typical F k := by
  obtain ⟨n,hm⟩ := sorted_maximum hk
  refine ⟨n,hm,?_⟩
  by_cases hn : n=2*k^2
  · subst n
    have ho : ¬(k%4=1 ∨ k%4=2) := fun hh => ht ⟨hh,hk,hm⟩
    exact .inl ⟨rfl,by omega,(sorted_top hk).mp hm⟩
  right
  by_cases h₁ : F*n < 2*(F*(k*(k-1))+k)
  · exact .inl h₁
  have h₂ : 2*(k*(k-1)) < n := by
    by_contra! hh
    have hw := Nat.mul_le_mul_left F hh
    rw [show F*(2*(k*(k-1)))=2*(F*(k*(k-1))) by ring] at hw
    omega
  have hg := hm.1
  rw [sorted_eq (by omega)] at hg
  obtain ⟨V,hV,G,hG,hc,hr,hs,hcard⟩ := hg
  have := hc.nonempty
  obtain ⟨a,ha,ha',_,hc',_⟩ := near_tests G (by omega) (.inr hk) hr hs (by omega)
  have he : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  have hu : a < k-1 := by
    by_contra! _
    have hn' : n=2*(k^2-1) := by omega
    exact sorted_never hk (hn' ▸ hm)
  have hn' : n=2*(k*(k-1)+a) := by omega
  rw [hn'] at h₁
  have hlo : k ≤ F*a := by
    rw [show F*(2*(k*(k-1)+a))=2*(F*(k*(k-1))+F*a) by ring] at h₁
    omega
  have hw : k%4=3 ∧ Pythagorean k a := by
    by_contra! hh
    exact h ⟨hk,a,ha,hu,hlo,hn' ▸ hm,fun hx => hh hx.1 hx.2⟩
  exact .inr ⟨hw.1,a,ha,hu,hlo,hn',hw.2⟩

theorem typical (F : ℕ) (hF : 1 ≤ F) :
    DensityZero (fun k => 17 ≤ k ∧ ¬Typical F k) := by
  apply ((atypical_zero F hF).or typical_top).mono
  rintro k ⟨hk,h⟩
  by_contra! he
  exact h (typical_pointwise hk he.1 fun h' => he.2 h'.1 h'.2.1 h'.2.2)

/-- The possible positive linear excess disappears on both residue classes. -/
theorem one_two (F : ℕ) (hF : 1 ≤ F) :
    DensityZero (fun k => 17 ≤ k ∧ (k%4=1 ∨ k%4=2) ∧
      ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
        2*(F*(k*(k-1))+k) ≤ F*n) := by
  apply (typical F hF).mono
  rintro k ⟨hk,ho,n,hn,h⟩
  refine ⟨hk,?_⟩
  rintro ⟨n',h',he⟩
  rw [hn.unique h'] at h
  rcases he with ⟨_,h₁,_⟩|h₁|⟨h₁,_⟩ <;> omega

/-- When the affine plane and Pythagorean alternatives are both unavailable. -/
theorem nonplane_overshoot (F : ℕ) (hF : 1 ≤ F) :
    DensityZero (fun k => 17 ≤ k ∧ ¬AffineBlocks k ∧
      (∀ a, ¬Pythagorean k a) ∧ ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
        2*(F*(k*(k-1))+k) ≤ F*n) := by
  apply (typical F hF).mono
  rintro k ⟨hk,ho,hp,n,hn,h⟩
  refine ⟨hk,?_⟩
  rintro ⟨n',h',he⟩
  rw [hn.unique h'] at h
  rcases he with ⟨_,_,h₁⟩|h₁|⟨_,a,_,_,_,_,h₁⟩
  · exact ho h₁
  · omega
  · exact hp a h₁

end
end MooreDensity.DetBox

