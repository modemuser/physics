"""Small library for run 1791: the walk V* = Rev diag(A, B) S8 on the half-step grid, with link phases."""
import numpy as np
# left multiplication by the quaternion units on (q0, q1, q2, q3)
Lx = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], float)
Ly = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], float)
Lz = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], float)
L = [Lx, Ly, Lz]
S8 = np.ones((8,8))/4 - np.eye(8)
Rev = np.kron(np.array([[0,1],[1,0]]), np.eye(4))
I4 = np.eye(4)
PiP = [(I4 - 1j*La)/2 for La in L]   # moves +1 half step
PiM = [(I4 + 1j*La)/2 for La in L]
def Fk(k, a):
    return np.cos(k[a]/2)*I4 - np.sin(k[a]/2)*L[a]
def Vk(k):
    A = Fk(k,2)@Fk(k,1)@Fk(k,0); B = Fk(k,0)@Fk(k,1)@Fk(k,2)
    D = np.zeros((8,8)); D[:4,:4] = A; D[4:,4:] = B
    return Rev@D@S8
def check_bands(k):
    ev = np.linalg.eigvals(Vk(np.asarray(k,float)))
    w = np.arccos(np.prod(np.cos(np.asarray(k)/2))); th = 0.5*np.arccos(np.prod(np.cos(k)))
    tgt = np.array([1,-1,np.exp(1j*w),np.exp(-1j*w),np.exp(1j*th),np.exp(-1j*th),-np.exp(1j*th),-np.exp(-1j*th)])
    return max(min(abs(e - tgt)) for e in ev)
