-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

theorem rayleigh_of_limits (P A B H : ℝ) (p a b h : ℕ → ℂ)
    (hp : Tendsto p atTop (𝓝 (P : ℂ))) (ha : Tendsto a atTop (𝓝 (A : ℂ)))
    (hb : Tendsto b atTop (𝓝 (B : ℂ))) (hh : Tendsto h atTop (𝓝 (H : ℂ)))
    (hn : ∀ᶠ n in atTop, ∀ y : ℂ, 0 < y.im →
      p n + Complex.I * a n + y * b n + Complex.I * y * h n ≠ 0) :
    P * H ≤ A * B := by
  by_contra hnot
  have hlt : A * B < P * H := lt_of_not_ge hnot
  have hD : (B : ℂ) + Complex.I * (H : ℂ) ≠ 0 := by
    intro heq
    have hB : B = 0 := by
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re heq
    have hH : H = 0 := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im heq
    simp [hB, hH] at hlt
  let r : ℕ → ℂ := fun n =>
    -(p n + Complex.I * a n) / (b n + Complex.I * h n)
  let z : ℂ :=
    -((P : ℂ) + Complex.I * (A : ℂ)) /
      ((B : ℂ) + Complex.I * (H : ℂ))
  have hzpos : 0 < z.im := by
    change 0 <
      (-((P : ℂ) + Complex.I * (A : ℂ)) /
        ((B : ℂ) + Complex.I * (H : ℂ))).im
    rw [Complex.div_im, ← sub_div]
    apply div_pos ?_ (Complex.normSq_pos.mpr hD)
    simp only [Complex.neg_im, Complex.neg_re, Complex.add_im,
      Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
    nlinarith
  have hnumlim :
      Tendsto (fun n => p n + Complex.I * a n) atTop
        (𝓝 ((P : ℂ) + Complex.I * (A : ℂ))) :=
    hp.add (tendsto_const_nhds.mul ha)
  have hdenlim :
      Tendsto (fun n => b n + Complex.I * h n) atTop
        (𝓝 ((B : ℂ) + Complex.I * (H : ℂ))) :=
    hb.add (tendsto_const_nhds.mul hh)
  have hzlim : Tendsto r atTop (𝓝 z) :=
    hnumlim.neg.div hdenlim hD
  have himlim :
      Tendsto (fun n => (r n).im) atTop (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp hzlim
  have hpos : ∀ᶠ n in atTop, 0 < (r n).im :=
    himlim.eventually (Ioi_mem_nhds hzpos)
  obtain ⟨n, hn', hpos'⟩ := (hn.and hpos).exists
  have hd : b n + Complex.I * h n ≠ 0 := by
    intro hd
    simp [r, hd] at hpos'
  have hmul :
      r n * (b n + Complex.I * h n) =
        -(p n + Complex.I * a n) := by
    dsimp only [r]
    exact div_mul_cancel₀ _ hd
  apply hn' (r n) hpos'
  calc
    p n + Complex.I * a n + r n * b n + Complex.I * r n * h n =
        (p n + Complex.I * a n) +
          r n * (b n + Complex.I * h n) := by ring
    _ = 0 := by rw [hmul]; ring

end Spin
