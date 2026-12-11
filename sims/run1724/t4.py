import math,numpy as np
sq=lambda d,j:(1+math.sqrt(2)*math.cos(d+2*math.pi*j/3))**2
def rat(d):
    m=np.sort([sq(d,j) for j in range(3)]); return m[1]/m[0],m[2]/m[1],m[2]/m[0]
print('guide 206.768283 16.8168 (1776.86/105.658)  3477.2')
for n,d in [('2/9',2/9),('sph third 0.18376',0.183762),('sqrt2/6',math.sqrt(2)/6),('sqrt6/9',math.sqrt(6)/9),('2pi/27',2*math.pi/27),('phi/3',math.atan(math.sqrt(.5))/3),('2/27',2/27),('sqrt3/18',math.sqrt(3)/18),('sqrt3/9',math.sqrt(3)/9),('4/18 via <a,a>/6',4/18),('sqrt3/pi=b/ (0.5513)',math.sqrt(3)/math.pi),('sph 0.5513',0.551286),('1/3',1/3),('sqrt2/3',math.sqrt(2)/3)]:
    print('%-24s delta=%.6f  ratios %.4f %.4f %.2f'%((n,d)+rat(d)))
