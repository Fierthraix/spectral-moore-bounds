module
public import GeneralObstruction
public import SecondOrdered

@[expose] public section
namespace SharpMoore.General


variable {p : ℕ} [Fact p.Prime]

def fastPow (x : ZMod p) (n : ℕ) : ZMod p := if n = 0 then 1 else x ^ ((n-1) % (p-1) + 1)

theorem fastPow_eq (x : ZMod p) (n : ℕ) : fastPow x n = x ^ n := by
  cases n with
  | zero => simp [fastPow]
  | succ n =>
    simp only [fastPow,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ,pow_succ (n := n)]
    have he := congrArg (fun i : ℕ => x^i) (Nat.mod_add_div n (p-1))
    simp only [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,mul_one] at he
    rw [he]

theorem reject {x : ZMod p} (r : x ≠ 0) (e : x^((p-1)/2) ≠ 1)
    (h : IsSquare x) : False := by
  obtain ⟨y,rfl⟩ := h
  have hp := (Fact.out : p.Prime)
  apply e
  rw [← sq,← pow_mul]
  rcases hp.eq_two_or_odd with htwo|ho
  · simp [htwo]
  have hu : y ≠ 0 := fun h => by apply r; simp [h]
  rw [show 2*((p-1)/2) = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hu

open ProjectiveMoore

def Eliminated (k : ℕ) := ∀ a, 1 < a → a ≤ k → a ∣ k*(k-1) → ¬Tests k a (k*(k-1)/a+1)

def Plateau (k : ℕ) := ∀ b : ℝ, Real.sqrt ((k:ℝ)-1) ≤ b → b ≤ Real.sqrt k →
    IsGreatest (attainable k b) (2*(k*(k-1)+1))

theorem complete_plateau {k : ℕ} (hk : 17 ≤ k) (hp : IsPrimePow (k-1)) (hx : Eliminated k) :
    Plateau k := by
  intro b hl hu
  constructor
  · have he : k-1+1 = k := by omega
    have hs : Real.sqrt (↑(k-1:ℕ)) ≤ b := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      exact hl
    have hm := projective_power hp hs
    rw [he,show (k-1)^2+(k-1)+1 = k*(k-1)+1 by
      nlinarith [congrArg (· * (k-1)) he]] at hm
    exact hm
  · rintro n ⟨V,hv,G,he,hc,hg,hs,rfl⟩
    have := hc.nonempty
    exact order_bound G hk hg (fun v t hv hz ev => (hs v t hv hz ev).trans hu) hx

end SharpMoore.General

