"""A non-radial test of the disc transport in Section 11.
This weight is chosen for a closed-form primitive. It is independent of the
merger tree, and no off-centre correction of the vector field is applied.
"""
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.special import expit

B, A = 0.12, 0.024
C = 1 - B


def ramp(r, lo, hi):
    """A flat smooth step and its radial derivative."""
    t = np.clip((r-lo)/(hi-lo), 1e-8, 1-1e-8)
    s = expit(1/(1-t) - 1/t)
    return s, s*(1-s)*(1/t**2 + 1/(1-t)**2)/(hi-lo)


def values(points):
    """Return the velocity numerator V and the field u = 1 - w."""
    x, y = points.T
    r = np.hypot(x, y)
    den = np.where(r == 0, 1, r)
    cos, sin = x/den, y/den
    eta, deta = ramp(r, .25, .65)
    zeta, dzeta = ramp(r, .34, .74)
    u = B + (A*cos - B/2)*deta/den
    # P(r,phi) = integral_0^r s u(s,phi) ds
    P = B*r**2/2 + (A*cos - B/2)*eta
    # P(1,phi) = A*cos(phi), with periodic primitive A*sin(phi).
    vr = (P - zeta*A*cos)/den
    vt = dzeta*A*sin
    return np.column_stack((vr*cos - vt*sin, vr*sin + vt*cos)), u


def flow(t, flat):
    v, u = values(flat.reshape(-1, 2))
    return (v / (1 - t*u[:, None])).ravel()


def check():
    angles = np.arange(8)*np.pi/4 + .153
    directions = np.column_stack((np.cos(angles), np.sin(angles)))
    primitive_error = 0.
    for direction in directions:
        def integrand(r):
            return r*values(r*direction[None, :])[1][0]
        integral = quad(integrand, 0, 1, points=[.25, .65],
                        epsabs=2e-13, epsrel=2e-13)[0]
        primitive_error = max(primitive_error, abs(integral - A*direction[0]))
    assert primitive_error < 1e-10
    radii = [.08, .22, .36, .51, .64, .76, .92, .98]
    points = np.vstack([r*directions for r in radii])
    h = 1e-5
    shifts = np.array([[0, 0], [h, 0], [-h, 0], [0, h], [0, -h]])
    start = (points[None, :, :] + shifts[:, None, :]).reshape(-1, 2)
    start = np.vstack([start, np.zeros((1, 2)), directions])
    sol = solve_ivp(flow, (0., 1.), start.ravel(), method="DOP853",
                    rtol=1e-12, atol=3e-14, max_step=.02)
    assert sol.success
    end = sol.y[:, -1].reshape(-1, 2)
    fixed = np.max(np.abs(end[-9:] - start[-9:]))
    target, xp, xm, yp, ym = end[:-9].reshape(5, -1, 2)
    dx, dy = (xp-xm)/(2*h), (yp-ym)/(2*h)
    det = dx[:, 0]*dy[:, 1] - dx[:, 1]*dy[:, 0]
    weight = 1-values(target)[1]
    jacobian = np.max(np.abs(weight*det-1))
    centre = np.max(np.abs(target[:8]-points[:8]/np.sqrt(C)))
    collar = np.max(np.abs(C*(1-(target[-16:]**2).sum(axis=1)) -
                           (1-(points[-16:]**2).sum(axis=1))))
    assert np.all(det > 0) and np.all(weight >= C-1e-12)
    assert jacobian < 2e-6 and max(centre, collar, fixed) < 5e-10
    print("Transport check at", len(points), "points with a non-radial weight")
    print("Radial integral error             %.3g" % primitive_error)
    print("Maximum |w(T) det(DT) - 1|      %.3g" % jacobian)
    print("Centre scaling error             %.3g" % centre)
    print("Outer annulus identity error     %.3g" % collar)
    print("Centre and boundary displacement %.3g" % fixed)
    print("Transport example passed. The general result requires the proof.")


if __name__ == "__main__":
    check()
