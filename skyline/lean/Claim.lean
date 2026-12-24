import MountainPasses
open Set MountainPasses.Skyline MountainPasses.Skyline.Observation

variable (S : ℝ → ℝ) {d : ℝ}

example (hd : 0 ≤ d) :
    outline (fun x y => S x - d * (1 - y^2)) (Icc (-1) 1) = S := same_outline S hd

example (a b y : ℝ) : grade (fun x => S x - d * (1 - y^2)) a b = grade S a b :=
  parallel S d a b y

-- Maximum gap below the outline, measured at the same horizontal position.
example (hd : 0 ≤ d) (X Y : ℝ → ℝ) (hc : ContinuousOn Y (Icc 0 1))
    (ha : Y 0 = -1) (hb : Y 1 = 1) :
    IsGreatest ((fun t => S (X t) - strip S d (X t) (Y t)) '' Icc (0:ℝ) 1) d :=
  by simpa only [same_outline S hd] using crossing S X hd hc ha hb
